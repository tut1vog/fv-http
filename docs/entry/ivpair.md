<!-- IV-XV（客户端、nginx 代理、nginx 源站的安全证明）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1476 -->
- IV-XV（客户端、nginx 代理、nginx 源站没有 SD 2.0 失步）：在函数模型上，对执行域 `ClientRun.Domain_w` 内任意长的执行，一个自己生成请求、自己读取响应、自己判断归属的 HTTP/1.1 客户端，与 nginx 代理、nginx 源站的行为合在一起，不构成 `TRUnits.Desync_u`（`WholeSafe.whole_safe`）。边界一致、归属正确与核心都不是前提。客户端数出的归属与代理的相同，是两边各自推出之后才证明的（`WholeSafe.whole_right`）；每个通信事实都进入了判断（`WholeSafe.whole_seen`），每个转发都绑定到自己的来源与请求（`WholeBound.whole_apart`），客户端的每一步都有对应的事实（`ClientTold.step_told`）。代理的状态不需要任何计数的条件（IV-O600 已消除，`BodyCount.length_ends`）；源站一侧的上限在 DELTA 的角色里（DELTA-O13）。两次交换的见证非空，把一个字节算给另一个请求就构成失步（`WholeWit.whole_two`、`WholeWit.whole_sharp`）。见 [`iv-xv.md`](iv-xv.md)。

<!-- entry results-proved 1477 -->
- IV-XVI（nginx 接 nginx 的 SD 2.1 迁移）：同一批历史转换成 `TRLink.JRun` 的执行，登记齐全。nginx + nginx 在指定函数模型及执行域内，依据 `ConnSide.conn_side` 提取的通信事实，满足 SD 2.1 的无失步性质（`WholeLinks.whole_run`、`WholeLinks.whole_record`、`WholeLinks.whole_sd21`）；客户端用于某个请求的每个八位组，取材都来自源站为同一请求生成的内容（`WholeLinks.whole_source`）。取材只看代理每一步从缓冲区实际取走了什么（`ConnDrawn.drawn`），“为第几个请求而作”另用处理程序的启动次数核对（`JobNo.job_answer`）。每条连接的事件不变、只把取材登记错，就被判为失步（`LinkWit.link_wrong`）。来源真实性在模型的步骤这一层成立，C 程序这一层仍是前提。结论登记在这个专用接口上，与正式接口 `TRLinks.pledge1` 的对应见 IV-XVIII。见 [`iv-xvi.md`](iv-xvi.md)。

<!-- entry results-proved 1478 -->
- IV-XVII（源站拒绝请求之后的 SD 2.0 判定）：nginx 源站可以拒绝请求时，代理与源站之间以及代理内部的转发仍没有 SD 2.0 失步，核心与 `Backed` 成立；对任意长的执行、任意一条拒绝规则成立（`RefusedLined.refused_safe`）。DELTA-III-B 的拒绝见证是它的实例，部分读取、错误响应与随后的关闭都在事实里（`RefusedWit.refused_told`）；把错误页的一个字节算给另一个请求就构成失步（`RefusedWit.refused_sharp`）。独立的客户端由 IV-XIX 接上。见 [`iv-xvii.md`](iv-xvii.md)。

<!-- entry results-proved 1479 -->
- IV-XVIII（两个 SD 2.1 接口的对应与拒绝响应的归属）：两个接口都能表达同一条连接时，`ConnSide.conn_side` 与正式接口 `TRLinks.pledge1` 的裁决相同，两个方向都成立（`PledgeSame.same_verdict`，条件 `Same_seen` 包括没有不属于任何消息的到达字节，即 `ss_loose`）；中间隔着代理时也相同，来源登记错误时两者都判为失步（`OverLink.same_relay`、`OverHops.hops_two`）。nginx + nginx 中，交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接在 `Keeps` 之下都能写成 `pledge1` 的执行（`OverNgx.ngx_expressed`、`OverHops.ngx_hops`）。源站的每个拒绝响应都有来源请求并受检查，不要求拒绝之前有读取事实（`RefusedStood.page_made`、`RefusedStood.all_safe`）。还没有写完的执行见 IV-XX。见 [`iv-xviii.md`](iv-xviii.md)。

<!-- entry results-proved 1480 -->
- IV-XIX（两个 nginx 都可以拒绝请求）：在指定配置、严格客户端和当前 HTTP/1.1 函数模型执行域内，即使 nginx 代理与 nginx 源站均允许拒绝请求，包含独立客户端的整条链路仍不存在 SD 2.0 所定义的失步（`WideWhole.both_safe`）。客户端按 RFC 9112 自己生成请求、读取响应、计数归属。客户端读走的每个错误页都归给它自己发出的请求（`WideWhole.both_right`），也按那个请求的方法决定有没有正文，包括 nginx 不接受的请求行（`RefusalSeen.page_method`）；代理拒绝之后不再向源站发出请求（`WideTwin.twins`）。两种拒绝都有见证（`RefusedFrontWit.refused_front`、`WideFrontWit.refused_client`）。见 [`iv-xix.md`](iv-xix.md)。

<!-- entry results-proved 1481 -->
- IV-XX（nginx + nginx 在任意时刻的正式 SD 2.1 结论）：客户端、nginx 代理、nginx 源站的任意长执行，在任何时刻都对应正式接口 `TRLinks.pledge1` 上的一个 `TRLink.JRun` 执行，登记齐全并与逐步登记相同，没有 SD 2.1 失步（`PartWhole.ngx_link`）；响应不需要写完，连接不需要结束。读到一部分的响应与客户端对它的使用，在正式扩展接口 `TRPart1` 上得到同样的结论（`PartWhole.ngx_link_part`，流式执行首选引用它）。给定历史都存在这样的执行；没有证明历史延长时它原地延伸，也没有证明它保持实际事件的全部先后。条件是连接再次使用时前一次交换允许保持连接。只收到第二个响应一部分的见证满足全部条件（`PartWit.part_two`）。见 [`iv-xx.md`](iv-xx.md)。

<!-- entry results-proved 1482 -->
- IV-XXI（nginx + nginx 的实际取材都在登记之内）：在指定的 nginx 1.31.10 代理与源站函数模型、严格客户端、角色配置及连接保持条件下，包含流式响应和部分响应使用的执行满足 SD 2.1 安全性质；模型定义的数据取材来源受到登记覆盖，实际取材关系下同样没有失步。对 nginx 代理写给客户端的每个字节，不引用登记，另行定义它的值取自哪些上游字节（`TakenFrom.wrote`），包括较早读入、之后才写出的内容与短写后继续发送的内容；证明每一项都在登记里（`TakenLink.took_taken`），上游请求为谁发出从程序状态提取，并证明与登记对应；两侧的生成与使用事实复用正式执行的投影，依据是 IV-XX 的观察对应。所以满足 `TRLinkReal.Registers`，实际取材下也没有失步（`TakenLink.ngx_registers`、`TakenLink.ngx_registers_part`）。决定正文读法的头部与正文字节属于同一条上游响应（`SameInstance.same_instance`）。不包括拒绝执行、完整分块覆盖、多客户端连接池和真实 C 程序的端到端保证。见 [`iv-xxi.md`](iv-xxi.md)。

<!-- entry results-proved 1484 -->
- IV-XXII（多个客户端共用上游连接时的跨客户端事务归属；一般理论评审通过，nginx 实例仍有对应前提）：任意多个客户端、任意多条上游连接的交错执行中，若每条连接自身没有失步，给出的内容都有登记、都曾被当作某个响应读取，则整体没有 SD 2.1 失步，当且仅当代理的账目正确，即给某个请求的内容取自它为同一个请求读到的响应（`PoolRight.ledger_exact`）。借用式连接池的三条规则保证账目，少任何一条都有反例（`PoolRule.lent_right`、`PoolRule.each_counts`）；按队列分发的做法不满足这三条，同样正确（`PoolRule.queue_right`）。在单位级的抽象模型上，源站与代理各自的保证合起来推出每个客户端只得到为它产生的内容；只要有一条连接自身会出错，就有客户端得到别人的内容（`PoolSource.whole_right`、`PoolSource.whole_exact`）。nginx 代理模型的共享连接池不增加失步（`PoolNgx.ngx_pool_exact`），前提是模型执行与 SD 执行的对应 `PoolNgx.Told`，DELTA-V 把它换成了逐条连接的前提。见 [`iv-xxii.md`](iv-xxii.md)。

<!-- entry results-proved 1486 -->
- IV-XXIV（两个 nginx 的拒绝执行迁移到 SD 2.1，函数模型层）：两个 nginx 都可以在任何位置拒绝请求时，满足连接保持条件的历史在任意时刻都对应正式扩展接口 `TRPart1` 上的一个 `TRLink.JRun` 执行，登记齐全，没有 SD 2.1 失步；客户端使用的每个字节，登记的来源与实际取材都由源站为同一个请求生成（`RefuseNgx.both_link`、`RefuseTaken.both_registers`），没有 `Real_desync`；自产错误页的每个字节由代理一步产生，值的种类分为固定文本、状态行、算出的长度、其他字段和正文，换成任何别的上游连接，同一步仍产生同一页（`RefusePage.self_step`、`RefusePage.self_page`），不由空登记推出；转发的每个字节，实际取材落在源站同一条响应之内，原样复制的字节与源站在那个位置写出的相同（`RefuseInstance.row_at_origin`）。一条连接上的一般定理：拒绝响应是最终响应并且是最后一个，拒绝之后不再读取，就不会错配（`RefuseConn.conn_refused`）。IV-XIX 的 SD 2.0 结论保持独立（`RefuseNgx.both_verdicts`）。两种拒绝都有见证（`RefuseWit.proxy_refuses`、`RefuseWit.origin_refuses`）。见 [`iv-xxiv.md`](iv-xxiv.md)。

<!-- entry results-proved 1488 -->
- DELTA-V（多个客户端共享上游连接的执行语义）：任意多个客户端、带连接池的 nginx 代理、每条连接对面的 nginx 源站，各方只通过字节相连（`PoolWorld.phist_w`）。代理自己的借出、归还与关闭记录确定每个上游请求为哪个客户端的哪个请求发出（`PoolLoans.loans_requests`）；客户端连接的关闭不改动上游连接（`PoolLoans.side_apart`）。已有的每个单客户端执行都逐个时刻嵌入新模型（`PoolOne.one_client`）；两个客户端先后使用同一条上游连接的执行中，前一个客户端的连接在复用之前已经关闭（`PoolTwo.two_clients`）。上游请求的发出对象，以及每个输出字节在写出步骤中登记的上游取材位置，可以直接交给 SD 2.1（`PoolGive.given`）。每条连接自身的 SD 执行也由模型的执行构造出来，合成的联合执行登记齐全、没有失步（`PoolSeen.pool_sd21`）。实际取材都在登记之内，`TRLinkReal.Registers` 五项成立（`PoolTaken.pool_registers`）：客户端实际使用的每个字节都有取材说明；凡取自上游的内容，其所有来源均对应同一客户端的同一请求（`PoolTaken.pool_real`）。代理自产的固定文字与分界字节可以没有上游来源。前提是 `PoolSeen.Fit`（代理读到的请求能够转发，代理写给源站的请求符合严格文法，客户端连接与上游连接上的消息文本都说明连接保持，SD 2.1 一侧的服务器等级取 `Must`）与机制前提 `PoolView.Alone`；`Fit` 没有从基线推出；限于 nginx 函数模型，不含错误页、分块的上游请求与升级。双客户端实例满足全部前提（`PoolTakenWit.two_taken`）。DELTA-V-C 去掉了代理写给源站的请求须符合严格文法、上游连接须由消息文本保持这两个前提，结论不变（`PoolWide.wide_whole`、`PoolWide.wide_real`）；对模型的每个执行，不加任何消息文本的前提，同一份上游响应不会被两个客户端用到（`PoolApart.pool_apart`）。见 [`delta-v.md`](delta-v.md)。

<!-- entry results-proved 1489 -->
- DELTA-D1-A（多个客户端的拒绝语义，支撑工作）：nginx 代理与每条连接对面的 nginx 源站都可以拒绝请求，客户端数量不限，共享连接池（`RefuseWorld.phist_r`）。代理拒绝时不借用、不改动任何上游连接（`PoolRefuse.refusal_apart`）；源站拒绝的是哪个客户端的第几个请求，由代理的借出记录确定（`RefuseWorld.or_refusal_of`，前提是没有请求以 HTTP/0.9 形式读完并且请求都能转发）。每个最终响应恰好有一个产生者，代理自己或某条连接上的某个响应，任意中间时刻都能读出，以后不变（`RefuseWorld.made_known`、`RefuseWorld.made_one`、`RefuseFacts.answered_stays`）；写给客户端的每个字节都有自产、转发或改写的说明（`RefuseFacts.each_octet`）。不含拒绝的旧执行原样嵌入（`RefuseWorld.phist_wide`）。两种拒绝各有多客户端实例（`RefuseTwo.beside_a_refusal`、`RefuseTwo.refused_by_origin`）。没有证明这些执行无失步。见 [`delta-d1-a.md`](delta-d1-a.md)。

<!-- entry results-proved 1489 -->
- DELTA-D1-B（多个客户端的分块请求语义，支撑工作）：D1-A 的共同历史中，客户端还可以用分块发送正文（`ChunkWorld.phist_c`，旧执行原样嵌入：`ChunkWorld.phist_chunks`）。代理边读边解码，读完以后才借用上游连接并以定长写出，没有 `Transfer-Encoding`，也没有 trailer（`ChunkFacts.proxy_wrote`）；源站读完的请求经借出记录对回客户端、请求次序与内容（`ChunkFacts.one_body`，前提是分块内容短于 $2^{63}$ 字节，DELTA-O41）。正文未完时没有借用连接，也没有写出任何字节（`ChunkFacts.mid_body`）。一个执行中同时有完整的分块交换、停在正文中间的客户端与连接复用（`ChunkTwo.chunks_beside`）。没有证明这些执行无失步。见 [`delta-d1-b.md`](delta-d1-b.md)。

<!-- entry results-proved 1490 -->
- DELTA-D2-A（任意外部输入下的整链执行语义，支撑工作）：D1-B 的共同历史中，客户端可以发送任意字节，接收规则是独立的参数（`OuterWorld.phist_o`；旧执行原样嵌入：`OuterWorld.strict_outer`）。客户端的自述、nginx 读到的请求、上游尝试是三种身份，只在字节上相遇：源站读完的请求可以对回它在客户端发送的字节中的范围（`OuterFacts.three_names`，前提是 `Sendable`）；客户端的自述与 nginx 读到的一段字节有区间一致、区间不符、没有说明三种关系（`OuterFacts.said_one`；区间一致只比较起止位置，不表示内容或消息一致）；更换意图不改变代理与源站的任何状态（`OuterWorld.words_apart`）。一个执行中有十一个客户端：三种正在读取正文时的拒绝、带 trailer 的正文、没有版本号的请求与连接复用并存（`OuterTwo.outside_beside`）。不符合严格文法的请求可以一路到达源站（`OuterTwo.loose_through`）。没有证明这些执行无失步。见 [`delta-d2-a.md`](delta-d2-a.md)。
- DELTA-D2-B（后续上游连接、多次尝试与重试，支撑工作）：同一个请求的各次尝试有各自的身份、次序与结束方式（完成、失败、放弃、取消，或仍未完成：`TryBook.one_end`），各在不同的上游连接上（`TryBook.other_conn`），除最后一次以外都被 nginx 放弃（`TryBook.all_but_last`）。默认配置与单个源站地址下，重试当且仅当缓存连接以 ERROR 失败，并且请求还没有开始发送或方法不是 `POST`、`LOCK`、`PATCH`（`TryRule.default_again`）。这条规则按 nginx 1.31.10 源码人工转写；这个模型有两处已知的过近似，由 D2-C2-A 增加的一层消除（DELTA-O77）。来自上游的响应只取自没有被放弃的那次尝试（`TryFacts.source_attempt`）。源站可以在 nginx 放弃并关闭连接之后才读完那次请求，同一个 `HEAD` 因此被源站读完两次（`TryTwo.retry_beside`）；`POST`、`LOCK`、`PATCH` 至多一次（`TryFacts.once_read_once`，前提是 `Sendable`）。没有证明这些执行无失步。见 [`delta-d2-b.md`](delta-d2-b.md)。
- DELTA-D2-C1（源站处理与请求生命周期，支撑工作）：同一联合执行中，源站读到哪里、读取结束没有、回答了没有分开表达；回答不改变读取位置（`NgxServe.apart`），读取位置只增不减（`NgxServe.reading_up`）。nginx 的 `return 200` 与静态文件两种源站配置都丢弃正文，不把它交给处理程序（`NgxServe.never_processed`；规则是 1.31.10 源码的人工转写）。源站可以停在任何位置，以后恢复或不恢复（`ServeJoint.may_wait`、`ServeJoint.may_hang`）；代理放弃尝试并关闭连接以后，源站仍能继续原来的步骤（`ServeJoint.goes_on_alone`），模型不把它迟到的回答登记为客户端响应的转发来源（`ServeJoint.late_unused`；实际取材属 DELTA-O70）。任何响应产生时，它所回答的请求都已开始到达（`ServeJoint.made_for`、`ServeJoint.never_before`，前提是 `Sendable`）。一个默认配置的实例包含提前回答、部分读取、连接复用、放弃后继续读与迟到回答（`ServeTwo.serve_beside`）。没有证明这些执行无失步。见 [`delta-d2-c1.md`](delta-d2-c1.md)。
- DELTA-O73-A（上游响应的事务对应）：在任意字节的多个客户端共享上游连接的每个执行、每个时刻，代理在一条连接上读到的第 `i` 个响应就是源站为第 `i` 次尝试产生的第 `i` 个响应，两端起点相同，读完时终点也相同（`UpOuter.responses_same`）；转发给客户端的响应恰好对应一次尝试与一个客户端请求（`UpOuter.transaction`）；一份源站响应的字节不会出现在两个客户端或两个请求的响应中（`UpOuter.responses_apart`），这把 `PoolApart.pool_apart` 的上游一半扩展到任意客户端、拒绝、分块与重试。被放弃的尝试以后得到的响应不会被使用（`UpOuter.failed_never`）。原来缺的是证明，不是模型事实。限于已建模执行；没有无失步的结论。见 [`delta-o73-a.md`](delta-o73-a.md)。
- DELTA-D2-C2-A（传输、重试与关闭，支撑工作）：在同一联合执行旁边记录传输与观察，程序的步骤不变（`TcpWorld.lay_under`）。每个方向上读取不超过到达，到达不超过写出（`TcpFacts.lines`）。一端关闭的那一步不改变另一端的任何状态（`TcpFacts.end_is_local`），nginx 只能在客户端的关闭到达之后才察觉它（`TcpFacts.found_later`）。重试当且仅当四项都成立：用的是缓存连接；失败原因是连接的结束；nginx 还没有察觉客户端离开；还没有调用写出，或方法不是 `POST`、`LOCK`、`PATCH`（`TcpFail.again_iff`）。旧模型多出的重试恰好被去掉（`TcpFail.retry_gate`、`TcpTwo.two_rules`）。每次尝试的结束都有记录（`TcpFail.log_book`）；记录的原因只满足模型规定的条件，不等于精确恢复了程序的具体原因；超时不引起重试（`TcpFail.timed_note`）。客户端发完请求后只关闭发送方向时，nginx 可以放弃而不回答，源站仍读完整个请求并回答（`TcpTwo.half_closed`，函数模型中的存在性见证，不是部署安全裁决）。规则是 nginx 1.31.10 源码的人工转写，没有时钟。没有证明这些执行无失步。见 [`delta-d2-c2-a.md`](delta-d2-c2-a.md)。
- DELTA-O91（旧实例与新传输模型的对应，支撑工作）：D2-B 与 D2-C1 的两个实例在上面这一层中都存在，没有放宽任何规则（`TcpOld.retry_there`、`TcpOld.serve_there`）。对每个不少于已读取、不多于已写出的到达时刻表，都有一个状态与次序相同的执行（`TcpWhen.lift_at`）。旧结论保留，解释收紧：两个实例中失败的原因只能是路径失败，不能是源站关闭了缓存连接（`TcpWhen.must_cut`）。没有时钟；带时钟的对应见 D2-C2-B，它也没有说明这些次序在默认时长内能否实现。见 [`delta-o91.md`](delta-o91.md)。
- DELTA-D2-C2-B（异常生命周期与计时器，支撑工作）：在上面这一层旁边加上 worker 与时钟，程序的步骤不变（`LifeWorld.life_under`），以前每个执行的程序状态与步骤都保留（`LifeOld.timeless`），没有超时的原样保留（`LifeOld.timeless_same`）；原始超时原因与时间次序没有普遍证明。计时器不早于期限处理，源码的 300 毫秒例外已写明（`LifeTime.never_early`）；同一 worker 内按期限次序处理，不同 worker 之间没有次序（`LifeTime.in_order`、`LifeTime.other_first`）。退出中的 worker 完成已有请求，以后的尝试都新建连接（`LifeEnd.quit_connects`）；开始退出后没有占用上游连接的请求不再重试，已占用缓存连接的尝试不在此列（`LifeEnd.quit_never_again`）；分配失败不引起重试（`LifeEnd.fault_not_again`）。实例中，worker 被结束时源站已写出整个响应，而客户端一个字节也没有收到（`LifeTwo.killed_beside`）；源站写出一部分响应后被结束，nginx 重试（`LifeTwo.part_answer`）。没有安全结论。见 [`delta-d2-c2-b.md`](delta-d2-c2-b.md)。
- DELTA-O93（连接的时间与次数上限，支撑工作）：在上面这一层旁边加上四项记录与四条规则，程序的步骤不变，执行只减少（`CapWorld.cap_under`）。默认配置下，每条客户端连接至多开始 1000 个请求，每条上游连接至多承载 1000 次尝试，每个 worker 至多缓存 32 条（`CapTime.thousand`）。达到上限以后，当前请求仍可继续处理，但连接不再具备复用资格（`CapTime.full_dn`、`CapTime.full_up`）；有完成当前请求后关闭上游连接的可达实例（`CapTwo.last_attempt`），没有证明请求最终完成或连接最终关闭。1 小时不是连接寿命的上限：超过以后仍可能再有一个请求（`CapTime.old_dn`、`CapTime.old_up`）。丢弃内容在开始 30 秒以后不再读取（`CapTime.thirty`）。worker 开始退出以后，旧连接上不再开始新的请求（`CapTime.quit_dn`、`CapTime.quit_up`）。满足四项条件的旧执行都有对应：客户端与上游连接的次数及当前状态在限度以内，建立过的上游连接总数不超过缓存容量（充分条件，不是部署的限制），延迟关闭的总时间不小于 5 秒；原来的超时原因与时间不保留（`CapOld.old_enters`）。见 [`delta-o93.md`](delta-o93.md)。
- DELTA-O95（缓存连接的淘汰与选择，支撑工作）：在上面这一层旁边给每个 worker 加上缓存的次序与三条规则，程序的步骤不变，执行只减少（`CacheWorld.cache_under`）。一次尝试取用自己 worker 中最近归还的连接，缓存为空时才新建（`CacheFacts.takes_head`）。缓存已满时，为归还的连接关闭的是最久未用的一条，那时没有请求在使用它（`CacheFacts.makes_room`）；腾出的位置只给那条连接，除非 worker 在中间被终止（`CacheFacts.room_used`）。不同 worker 的缓存没有共同的连接（`CacheFacts.apart_workers`）；退出的 worker 不取用也不归还（`CacheFacts.quit_line`）。默认容量 32 处有淘汰的可达实例（`CacheTwo.full_cache`）。见 [`delta-o95.md`](delta-o95.md)。
- DELTA-O92（其余旧实例在最新模型中的核对，支撑工作）：连接复用、分块正文、两端的拒绝与任意字节的客户端的旧实例，都在含时钟、上限与缓存次序的模型中（`OldTwo`）；进入条件允许 nginx 延迟关闭（`OldOne.one_kept`）。默认配置下，已经回答的请求可以在 5 秒没有数据以后被源站放弃，而代理的缓存中连接仍然打开（`OldEnd.end_by_timer`）；客户端连接因 `keepalive_timeout` 关闭时，同一个 worker 仍空闲的上游连接必定晚至少 15 秒才开始空闲（`OldEnd.keep_gap`）。没有新的安全结论。见 [`delta-o92.md`](delta-o92.md)。

<!-- entry results-proved 1491 -->
- DELTA-O72-A（任意发送客户端与 SD 2.2 接口，支撑工作）：现有接口够用，不修改定义。没有文法的客户端连接满足 SD 2.2 的全部要求（`OuterConn.outer_lawful`），可以与严格客户端在同一个执行中裁决，整体失步恰好是各类来源之和（`OuterMany.mixed_is`）。去掉客户端的自述，只改变它与代理的请求边界（`OuterConn.unmark_side`）；归属未知登记为未定，不算安全也不算失步。联合执行的每个客户端在每个时刻都可以读成这样的连接（`OuterSeen.seen_run`）；有一个发送不合法、响应方向没有失步的执行（`OuterSeenWit.seen_beside`）。客户端数错消息并因此错误使用响应时，代理没有错误也有归属违反（`OuterWit.misled_wrong`）。没有证明一般执行无失步。见 [`delta-o72-a.md`](delta-o72-a.md)。

<!-- entry results-proved 1491 -->
- DELTA-O84（nginx 静态文件源站怎样决定响应，支撑工作）：nginx 1.31.10 自带配置下，响应是请求与文件系统结果的函数（`NgxFile.reply`，源码的人工转写）；头部写出的长度与计划发送的内容相同，包括多段 206（`NgxFile.reply_len`；它说的是计划，不是实际写出的历史）。条件请求与 RFC 9110 参考语义的判断只在四种情形不同，四种在模型中都可达；它们改变响应的选择，在当前模型和已覆盖的发送规则内没有造成响应定界不一致（`NgxFileRfc.verdicts`、`NgxFileRfc.all_four`；前提是两边对标签与日期的读取一致）。条件不成立的 412 以后连接一定关闭，即使头部写着保持连接（`NgxFileRun.last_request`、`NgxFileTwo.ends_412`）；发送中文件变短或出错时，响应停在中途，连接不再使用（`NgxFileRun.mute_short`）。没有证明这些执行无失步。见 [`delta-o84.md`](delta-o84.md)。
- DELTA-O94-A（静态文件源站的独立角色接口，支撑工作）：nginx 1.31.10 自带配置的静态文件源站是独立的组件，接口对通信对端不施加特定品牌或安全性质要求（`NgxFileRole.file_fits`）。联合系统需要证明源站投影满足初态和逐步转移条件：到达的输入只能延伸，各连接按照独立源站规则演进（`Service.Hosted`）。证明以后，系统的每个执行在源站一侧都是源站自己的执行（`Service.host_hist`）；任意若干条连接上的执行可以同时出现，接口没有排除源站的执行（`Service.family`）。处理程序生成的每个响应，都记下依据哪个请求与哪个文件结果（`NgxFileRole.record_right`），事实一旦成立就一直成立（`NgxFileRole.hosted_tells`）。结论只适用于已建模的执行。与 HAProxy 的联合执行（O94-B）没有做，也没有无失步的结论。见 [`delta-o94-a.md`](delta-o94-a.md)。
- DELTA-D3-A（HAProxy 的独立角色与共享连接池，支撑工作）：HAProxy 3.5.0 默认配置下，任意多个客户端共用上游连接的执行模型，不涉及对端是谁。下一个请求只在上一个请求写完、它的最终响应按 HAProxy 的解析读完以后，才出现在同一条上游连接上（`HapPoolLine.line_all`）。池中的连接没有请求在使用，到达的字节都已读过（`HapPoolLine.pool_all`）。客户端连接的第一个请求总是得到新连接（`HapPoolLine.first_new`）；需要 NTLM 或 Negotiate 认证的连接变为专用以后，只有一个客户端使用（`HapPoolLine.bound_to`）。取自上游的响应，都取自 HAProxy 认为在回答这个客户端这个请求的那条消息（`HapPoolFacts.pool_paired`）；源站是否同意，没有说明。有两个客户端先后使用一条连接的实例（`HapPoolTwo.two_clients`）。没有安全结论。见 [`delta-d3-a.md`](delta-d3-a.md)。
- DELTA-D3-B（HAProxy 与 nginx 静态文件源站的联合执行，支撑工作）：DELTA-D3-A 的连接池与带传输、计时器、worker、次数与年龄上限的静态文件源站处在同一个执行中，只共享连接编号，各自解析与记录（`HapFileWorld.joint_hap`、`HapFileWorld.joint_srv`）。源站读到的每个字节属于唯一一个客户端的唯一一个请求，源站给出的每个响应由此追溯到客户端请求的字节（`HapFileFacts.read_owned`、`HapFileFacts.made_traced`）。请求编号取自 HAProxy 对客户端输入的解析记录，客户端自身声明的请求身份及边界尚未建模。`keepalive_timeout` 是参数，75 秒与 65 秒各有推论。一个具体执行：两个客户端先后使用同一条上游连接，随后它空闲满 65 秒，由 nginx 关闭（`HapFileTwo.shared_then_closed`）。双方对响应边界是否一致没有证明（SK-Q3）；响应生成与部分写出的交互不在模型中（DELTA-O96），边收边发的响应由 DELTA-O97 补充。没有安全结论。见 [`delta-d3-b.md`](delta-d3-b.md)。
- DELTA-O97（HAProxy 边收边发的响应，支撑工作）：HAProxy 3.5.0 在响应收完以前就转发已收到的部分，这些执行现在有模型。读取与写出各自前进，写出的不超过已读的，已读的不超过已到达的（`HapFlowSays.in_order`）。HAProxy 写给客户端的每个正文字节对回上游连接上的一个确定位置（`HapFlowSays.every_octet`），与 nginx 静态文件源站联合时对回源站某个响应中的一个字节（`HapFlowWorld.given_made`）。中途断开时已写出的部分不变，上游连接不归还连接池：上游一侧结束以后不再读取，已读的仍可以写出（`HapFlowSays.cut_up`）；客户端一侧结束以后不再写出（`HapFlowSays.cut_down`、`HapFlowSays.not_kept`）。原有的连接池执行与联合执行都包含在内，新执行也都对应原有的执行（`HapFlow.pool_under`、`HapFlowWorld.joint_in`）。不含分块响应（DELTA-O102）。没有安全结论。见 [`delta-o97.md`](delta-o97.md)。

<!-- entry roadmap-done 2076 -->
| 具体实现验证 IV-XV（IV1200–IV1244） | 验收为 A，`WholeSafe.whole_safe` 冻结为第二个实现组合的安全定理：nginx 接 nginx 的 SD 2.0 映射覆盖与安全证明。第一步是上游连接与代理内部，第二步接上独立的客户端。验收后消除了代理与源站正文计数的条件（IV-O600、DELTA-O13）。登记的 IV-O603、IV-O604 由 IV-XVII、IV-XVI 完成，IV-O601、IV-O602 推迟 | `implementations/pair/`、[`iv-xv.md`](iv-xv.md) |

<!-- entry roadmap-done 2077 -->
| 具体实现验证 IV-XVI（IV1245–IV1261） | 裁决 B，当时 SD 2.1 接口的对应尚未完成。nginx + nginx 在指定函数模型及执行域内，依据 `ConnSide.conn_side` 提取的通信事实，满足 SD 2.1 的无失步性质。IV-O604 在函数模型的步骤级来源真实性范围内关闭。`WholeLinks.whole_sd21` 与 SD 2.0 的 `WholeSafe.whole_safe` 分开登记。余下的部分登记为 IV-O605（与 `TRLinks.pledge1` 的对应，已由 IV-XVIII、IV-XX 在限定范围内关闭）与 IV-O606（C 程序一层的来源） | `implementations/pair/`、[`iv-xvi.md`](iv-xvi.md) |

<!-- entry roadmap-done 2078 -->
| 具体实现验证 IV-XVII（IV1262–IV1267） | 裁决 A，限定源站拒绝子任务，IV-O603 关闭：源站拒绝请求之后，上游连接与代理内部的 SD 2.0 判定（IV-O603）。余下的 IV-O608（拒绝之前没有读取事实时，错误响应的归属）与 IV-O607（客户端一侧）分别由 IV-XVIII、IV-XIX 关闭 | `implementations/pair/`、[`iv-xvii.md`](iv-xvii.md) |

<!-- entry roadmap-done 2079 -->
| 具体实现验证 IV-XVIII（IV1268–IV1281） | 裁决 A，限定两个接口的共同可表达域。IV-O605 第一步完成：两个接口都能表达的连接上，`ConnSide.conn_side` 与 `TRLinks.pledge1` 裁决一致，nginx + nginx 中交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接有对应的执行。IV-O608 关闭：拒绝响应的归属都受检查。IV-O605 第二步（流式执行）由 IV-XX 承接 | `implementations/pair/`、[`iv-xviii.md`](iv-xviii.md) |

<!-- entry roadmap-done 2080 -->
| 具体实现验证 IV-XIX（IV1282–IV1311） | 裁决 A，限定 SD 2.0 函数模型。IV-O607 关闭：客户端、nginx 代理、nginx 源站，两个 nginx 都可以拒绝请求时没有 SD 2.0 失步。由 IV-XXIV 迁移到 SD 2.1 并补上实际取材 | `implementations/pair/`、[`iv-xix.md`](iv-xix.md) |

<!-- entry roadmap-done 2081 -->
| 具体实现验证 IV-XX（IV1312–IV1329） | 裁决 A。IV-O605 关闭，限当前函数模型执行域内的正式接口接入义务：nginx + nginx 在任意时刻都有正式接口 `TRLinks.pledge1` 上的 `TRLink.JRun` 执行，没有 SD 2.1 失步。响应到齐之前的使用由正式扩展接口 `TRPart1` 表达 | `implementations/pair/`、[`iv-xx.md`](iv-xx.md) |

<!-- entry roadmap-done 2082 -->
| 具体实现验证 IV-XXI（IV1330–IV1343） | 裁决 A，限函数模型层。来源真实性：nginx 代理的实际取材都在登记之内，满足 `TRLinkReal.Registers`；头部与正文属于同一条上游响应。C 程序一层仍由 IV-O606 承接 | `implementations/pair/`、[`iv-xxi.md`](iv-xxi.md) |

<!-- entry roadmap-done 2084 -->
| 具体实现验证 IV-XXII（IV1344–IV1363） | 评审通过：一般理论取 A，nginx 实例的 SD 2.1 安全证明取 B，仍以 `PoolNgx.Told` 为前提，由 A4 承接。多客户端连接池的事务归属：代理账目充分且必要；两种保持账目的机制；源站保证与代理保证的组合；nginx 代理模型与 Node.js 源站模型的实例 | `implementations/pair/`、[`iv-xxii.md`](iv-xxii.md) |

<!-- entry roadmap-done 2086 -->
| 具体实现验证 IV-XXIV（IV1368–IV1395） | 裁决 A，限函数模型层；真实来源补证 IV-F609、IV-F610、IV-F611 关闭。两个 nginx 都可以拒绝请求的执行接到 SD 2.1 的正式扩展接口 `TRPart1`，没有失步，实际来源满足 `Registers`，没有 `Real_desync`；SD 2.0 的结论保持独立 | `implementations/pair/`、[`iv-xxiv.md`](iv-xxiv.md) |

<!-- entry roadmap-done 2088 -->
| 多客户端与连接池语义 DELTA-V（第一阶段） | 用户裁决 A，七项验收标准通过。多客户端、共享连接池与多个源站的执行模型；借用记录确定归属；单客户端嵌入；两客户端见证；来源事实的交付边界。整体安全命题由 SK 协同确定 | `implementations/pair/`、[`delta-v.md`](delta-v.md) |
| 多客户端联合执行与实际取材 DELTA-V-B | 执行域内每个执行的联合 SD 执行，没有失步；双客户端实例满足前提；实际取材与 `Registers` 五项；给 SK 的接口。nginx 连接池方向此后由 SK 的具体问题驱动 | `implementations/pair/`、[`delta-v.md`](delta-v.md#handover) |
| 去掉上游请求的严格文法前提 DELTA-V-C | DELTA-O52 剩余义务的一部分：多客户端的无失步、`Registers` 与实际来源不再要求代理写出的请求严格，也不要求上游的消息文本保持连接；SK-II-B 的两项逐连接条件已证，跨客户端归属对模型的每个执行成立 | `implementations/whole/`、[`delta-v.md`](delta-v.md#v-c) |
| 多客户端拒绝语义 DELTA-D1-A | 评审为 A−，D1-A-F01、F02 已整改（2027-01-01）。代理与源站的拒绝进入多客户端执行；被拒绝请求的身份（源站拒绝时有条件）、错误页由谁产生、每个字节的来源，能从每个时刻的状态读出；旧执行原样嵌入；两种拒绝各有多客户端实例；SD 2.2 六项接口逐项核对。余下 DELTA-O65 至 O68 | `implementations/pair/`、[`delta-d1-a.md`](delta-d1-a.md) |
| 多客户端分块请求语义 DELTA-D1-B | 评审 A−（2027-01-01）。分块正文进入含拒绝与连接池的共同历史；客户端发送、代理读取、代理写出、源站读取四处分别可提取，已读完的请求互相对应；默认配置下上游请求总是定长；完整交换、未完前缀与连接复用在同一个实例中。余下 DELTA-O70、O71 | `implementations/pair/`、[`delta-d1-b.md`](delta-d1-b.md) |
| 任意外部输入的整链语义 DELTA-D2-A | 评审 A−，D2-A-F01、F02 已整改（2027-01-01）。客户端可以发送任意字节，发送与接收规则分开；客户端自述、代理读取、上游尝试三种身份分别可提取，事实、没有与未知分开；DELTA-O71 的两项 P0 与 DELTA-O68 已关闭（均可达）；D1-B-F02、F03 的实例已补。余下 DELTA-O70、O71-C、O72-B | `implementations/pair/`、[`delta-d2-a.md`](delta-d2-a.md) |
| 任意发送客户端的接口适用性 DELTA-O72-A | 评审 A（2027-01-01），已关闭。现有 SD 2.2 接口够用，不修改定义；只有客户端与代理的请求边界需要合法发送；任意发送的客户端与严格客户端可以在同一个执行中裁决；从联合执行的每个时刻读出连接；发送不合法而响应方向没有失步的实例。DELTA-O80 已裁决：按实际使用判定违反，责任归因另行报告。余下 DELTA-O72-B | `implementations/models/attribution/`、`implementations/whole/`、[`delta-o72-a.md`](delta-o72-a.md) |
| 后续上游连接、多次尝试与重试 DELTA-D2-B | 评审 A−，D2-B-F01 已整改（2027-01-01）。多条上游连接上的尝试、结束方式、读写历史与响应来源可从同一个执行提取；默认基线的重试规则按源码人工转写，不可达的种类已登记；DELTA-O9 的执行语义部分关闭。余下 DELTA-O73、O70，以及 P0 的 DELTA-O74 至 O76（源站提前响应、不读完正文、挂起）与 O77（重试状态的过近似，已由 D2-C2-A 在当前模型内关闭） | `implementations/pair/`、[`delta-d2-b.md`](delta-d2-b.md) |
| 源站处理与请求生命周期 DELTA-D2-C1 | 评审 A（2027-01-01），已闭合。两种 nginx 源站配置的规则已核对；提前回答、部分读取、放弃与挂起可以从同一个执行逐时刻提取；DELTA-O74、O75 在当前 nginx 处理模型中完成，O76 的无时钟部分完成，超时转 D2-C2。DELTA-O77 由下一行关闭。DELTA-O84（静态文件源站）见下。余下后续批次 P0 的 O83，以及 P1 的 DELTA-O73、O70。nginx 默认配置的 P0 语义尚未宣布完成 | `implementations/models/nginx/`、`implementations/pair/`、[`delta-d2-c1.md`](delta-d2-c1.md) |
| 上游响应的事务对应 DELTA-O73-A | 评审 A−，O73-A-F01、F02 已整改（2027-01-02），已关闭。现有联合执行的事实足以证明代理读到的响应就是源站为同一次尝试产生的响应，覆盖任意客户端、每条上游连接、重试、拒绝、提前响应与中止。余下 O73-B：写成每条连接的 `END-2.1` 裁决与 `SD-2.1` 执行。总裁决不变 | `implementations/whole/`、[`delta-o73-a.md`](delta-o73-a.md) |
| 传输、重试与关闭 DELTA-D2-C2-A | 评审 A−，D2-C2-A-F01、F02 已整改（2027-01-01）。写出、到达与读取分开，关闭、到达与察觉分开，两端互不提前影响；DELTA-O77 在当前模型内关闭，O76 事件层完成。余下均为 P0，依次为 DELTA-O91（见下一行）、D2-C2-B（异常生命周期与 COV-44）、DELTA-O90（计时器的时长）、DELTA-O84（静态文件源站），最后是 D2-FINAL（nginx 差分语义完整性复核）。nginx 默认配置的 P0 语义尚未宣布完成 | `implementations/pair/`、[`delta-d2-c2-a.md`](delta-d2-c2-a.md) |
| 旧实例与新传输模型的对应 DELTA-O91 | 评审 A（2027-01-02），已关闭。两个旧实例都在新的一层中，旧结论保留，失败原因收紧为路径失败。其余旧实例见 DELTA-O92 一行 | `implementations/pair/`、[`delta-o91.md`](delta-o91.md) |
| 异常生命周期与计时器 DELTA-D2-C2-B、DELTA-O90 | 评审 A−，D2-C2-B-F01、F02 已整改（2027-01-02）。响应的部分交付、重载与退出、分配失败与释放、计时器的期限与处理次序都在同一个执行中；DELTA-O90 在当前计时器范围内关闭；COV-44 的 nginx 部分登记为当前模型完成，HAProxy 部分仍为 OPEN。余下 P0 的 DELTA-O94；DELTA-O93 见下一行 | `implementations/pair/`、[`delta-d2-c2-b.md`](delta-d2-c2-b.md) |
| 连接的时间与次数上限 DELTA-O93 | 评审 A−，O93-F01、F02 已整改（2027-01-02），在当前范围内关闭。延迟关闭的总时间、客户端连接与上游缓存连接的年龄和次数、缓存大小、达到上限以后的复用资格，以及与退出、重载的关系都在同一个执行中；上限是参数，默认值是推论。旧执行进入的充分条件已给出，供 DELTA-O92 使用。DELTA-O95（缓存连接的淘汰与选择）见下一行 | `implementations/pair/`、[`delta-o93.md`](delta-o93.md) |
| 缓存连接的淘汰与选择 DELTA-O95 | 评审 A−，O95-F01 已整改（2027-01-02），在当前范围内关闭；模型的三项近似须在 D2-FINAL 汇总。每个 worker 的缓存有次序，取用最近归还的一条，缓存为空时才新建，已满时关闭最久未用的一条；与年龄、次数上限和 worker 退出的共同作用在同一个执行中；有默认容量 32 处的可达实例。旧执行进入的充分条件已给出，供 DELTA-O92 使用 | `implementations/pair/`、[`delta-o95.md`](delta-o95.md) |
| 其余旧实例在最新模型中的核对 DELTA-O92 | 评审 A−，O92-F01、F02 已整改（2027-01-02），已关闭。九个旧实例都在含 O93 与 O95 的模型中，旧陈述不变；`ServeTwo.may_end` 补上了 5 秒计时器到期的执行；撤回 `refused_by_origin` 中源站先关闭的次序立即可达的解释 | `implementations/pair/`、[`delta-o92.md`](delta-o92.md) |
| nginx 默认配置语义的覆盖审查 DELTA-D2-FINAL | 评审 A−，D2-FINAL-F01、F02 已整改（2027-01-02），D2 阶段性闭合。默认配置的行为、模型多出的执行、SD 判定事实与缺口分级各有清单。**nginx 默认配置的 P0 语义不能宣布完成**：余下 DELTA-O96（响应生成与部分写出之间的交互，两个源站角色）与 DELTA-O94-B（静态文件源站接入联合执行）；其余为 P1 的安全证明，首位是 DELTA-O73。DELTA-O96 暂缓，不阻塞 D3-A。没有新的定理 | [`delta-d2-final.md`](delta-d2-final.md) |

<!-- entry roadmap-done 2088 -->
| nginx 静态文件源站 DELTA-O84 | 评审 B+（2027-01-02），F01、F02 已整改。文件内容、范围请求、条件请求、错误页与发送失败都已写进源站的执行，并与 RFC 9110 参考语义对照。独立角色接口由 DELTA-O94-A 提供，还没有接入与 HAProxy 的联合执行（DELTA-O94-B，P0）；响应生成与部分写出之间的交互没有完全覆盖。nginx 默认配置的 P0 语义尚未宣布完成 | `implementations/models/nginx/`、[`delta-o84.md`](delta-o84.md) |
| 静态文件源站的独立角色接口 DELTA-O94-A | 评审 A−（2027-01-02），O94-A-F01 已整改，O94-A 关闭。源站是独立的组件；联合系统需要证明源站投影满足初态和逐步转移条件（`Service.Hosted`）；执行状态记下每个响应的来由，事实可以逐时刻提取。已有的多客户端联合执行满足同一接口（`ServeHost.any_hosts`）。余下 O94-B：在 D3 中与 HAProxy 的联合执行接通 | `implementations/models/common/Service.v`、`implementations/models/nginx/`、[`delta-o94-a.md`](delta-o94-a.md) |
| HAProxy 的独立角色与共享连接池 DELTA-D3-A | 评审 A−（2027-01-02），F01、F02 已整改，COV-29 在当前范围内关闭。默认 `http-reuse safe` 的连接池、专用连接与重试都在执行模型中，HAProxy 自己的跨客户端配对已证。余下：与静态文件源站的联合执行（DELTA-O94-B）、超时（COV-18）、HTTP/2 客户端（COV-32）、异常生命周期（COV-44）、分块响应（DELTA-O102）；边收边发由 DELTA-O97 补充 | `implementations/models/haproxy/`、[`delta-d3-a.md`](delta-d3-a.md) |
| HAProxy 与 nginx 静态文件源站的联合执行 DELTA-D3-B | 评审 A−（2027-01-02），F01、F02 已整改，DELTA-O94 关闭。同一次联合执行、多客户端共享上游连接的实例、源站的完整生命周期、`keepalive_timeout` 参数化与 65 秒实例、SD 2.3 事实清单。余下：DELTA-O96，然后是 D3-FINAL；响应归属的安全结论归 SK | `implementations/models/joint/HapFile*.v`、`implementations/models/nginx/NgxServer*.v`、[`delta-d3-b.md`](delta-d3-b.md) |
| HAProxy 边收边发的响应 DELTA-O97 | 评审 A−（2027-01-02），限定范围关闭：由长度、无正文的规则或连接关闭定界的响应。部分转发、读取与写出的独立进度、中途断开、正文逐字节来源、连接归还，以及与连接池和联合执行的双向兼容。余下：分块响应（DELTA-O102，`BL-HAP-NGX/1` 为 P1，Node.js 与 Tomcat 两条基线为 P0） | `implementations/models/haproxy/HapFlow*.v`、`implementations/models/joint/HapFlow*.v`、[`delta-o97.md`](delta-o97.md) |

<!-- entry limitations-scope 3506 -->
| 客户端、nginx、nginx 没有失步（IV-XV） | 只在函数模型上成立，执行域与 DELTA-II-B 相同。已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含。只有一个客户端、一条客户端连接（IV-O601；多个客户端见 IV-XXII）。客户端按严格文法发请求，发送任意字节的客户端不在内（DELTA-O61）；代理到源站一侧已由 DELTA-III-D 去掉这个要求。代理与源站都没有正文计数的条件；响应正文的长度小于 $2^{63}$ 是源站角色自己的规则（DELTA-O13-D，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)）。不含分块、以关闭定界的响应、拒绝之后的错误响应（另见 IV-XVII 与 IV-XIX）与 HTTP/0.9 形式的请求。响应的来源是模型在写出时记下的，它与 C 程序实际生成过程的对应是前提（IV-O606，见 [`iv-xvi.md`](iv-xvi.md)）；以冻结的 SD 2.0 为基线。101 与隧道在模型之外，所以两个 nginx “没有离开 HTTP”是模型范围。清单见 [`iv-xv.md`](iv-xv.md) 第七节 |

<!-- entry limitations-scope 3507 -->
| nginx 接 nginx 的 SD 2.1 结论（IV-XVI） | 执行域与前提同上一行。来源登记取自模型的步骤，登记正确已证明；C 程序写出时使用的请求对象、上游缓冲区与模型的对应没有证明（IV-O606）。结论登记在流式执行的专用接口 `ConnSide.conn_side` 上。正式接口 `TRLinks.pledge1` 要求写出前已知响应全文；满足连接保持条件 `PartWhole.Kept` 的历史，在任意时刻都有正式接口上的一个 `TRLink.JRun` 执行，没有失步（IV-XX）。这个执行满足因果约束，但没有证明它随历史延长原地延伸，也没有证明它保持实际事件的全部先后；不满足时结论仍只在专用接口上。`Kept` 还包含：代理写给源站的请求是严格的（`OverNgx.Writes`，DELTA-O63）。响应到齐之前的使用写在正式扩展接口 `TRPart1` 上。取材列表以代理的一步为单位，在本执行域内，转发响应新增八位组时列表不为空（`Forward.domain_nonempty`）；逐字节的上游数据来源都在列表里，由 IV-XXI 在模型层证明。IV-O606 只有局部的 C 证明，保留 OPEN。见 [`iv-xvi.md`](iv-xvi.md) 第四、六、十节 |

<!-- entry limitations-scope 3508 -->
| 源站拒绝请求之后没有失步（IV-XVII） | IV-XVII 只到代理写给客户端的响应为止；独立的客户端与代理自己的拒绝由 IV-XIX 补上（[`iv-xix.md`](iv-xix.md)）。结论只在 SD 2.0 下，`WholeSafe.whole_safe` 与 `WholeLinks.whole_sd21` 仍不含拒绝；含拒绝的 SD 2.1 结论见 IV-XXIV。源站的错误页须带有正确的长度。拒绝之前没有登记读取事实的执行也在域内；IV-XVIII 补上了请求起点，错误响应的归属受检查，但这不说明源站是否读过那个请求（IV-O608）。拒绝规则的依据见 [`delta-iii-b.md`](delta-iii-b.md)，见 [`iv-xvii.md`](iv-xvii.md) 第四节 |

<!-- entry limitations-scope 3510 -->
| 多个客户端共用上游连接（IV-XXII） | 一般定理中，每条连接自身没有失步是前提。nginx 模型的执行与 SD 2.1 执行的对应写成前提 `PoolNgx.Told`。对 nginx + nginx，DELTA-V 在它的执行域内证明了这两项（见下一行）。nginx 代理模型只含普通步骤，不含错误页、分块与升级。`PoolNode` 的代理是抽象规则，不能登记为 nginx 与 Node.js 的组合结论。`PoolNgx.Told` 只说已登记的取材有对应的步骤。归属正确不包括各响应的发送事件在时间上不交错，也不包括响应最终交付。正在使用的连接不被别的请求取用（`PoolView.Alone`）是可信前提。模型与 C 程序的对应来自源码阅读。见 [`iv-xxii.md`](iv-xxii.md) 第五至七节 |

<!-- entry limitations-scope 3511 -->
| 拒绝请求之后没有 SD 2.1 失步（IV-XXIV） | 执行域与 IV-XIX 相同，另需连接再次使用时前一次交换允许保持连接，并且代理写给源站的请求是严格的（`RefuseNgx.Kept_b`，DELTA-O63；整链结论的 `OneRegister.one_registers` 不要求上游一侧的这两条）。执行里对被拒绝的请求记为读了零个字节，只表示没有登记读取，不表示没有读过。实际取材由模型中产生字节的步骤定义，不是测量 C 程序得到的。自产错误页中其他字段与正文的取值由模型留作任意，只证明它们不来自上游，没有证明它们不含客户端请求的内容。联合执行只保证因果次序，不保持实际事件的全部先后。C 程序一层仍是前提（IV-O606）。见 [`iv-xxiv.md`](iv-xxiv.md) 第五节 |

<!-- entry limitations-scope 3511 -->
| 多个客户端的拒绝语义（DELTA-D1-A） | nginx 函数模型，只有执行模型与事实，没有“拒绝执行无失步”的结论。模型允许拒绝，不表示程序一定拒绝；规则、上限与错误页文本的依据同 DELTA-III-B。机制前提 `PoolView.Alone`。确定“被源站拒绝的是哪个客户端的请求”另需 `No_nine`、`Passable`（两者都约束所有客户端）以及源站当前的请求不是 HTTP/0.9 形式，尚未由模型推出（DELTA-O65）。HTTP/0.9 形式的请求在联合执行中是否可达尚未确定（DELTA-O68）。SD 2.2 已有多客户端的组合接口（[`fs-s12.md`](fs-s12.md)），这些执行满足它的对应关系还没有证明（DELTA-O66-B）。源站拒绝之后连接不再放回连接池，只有实例（DELTA-O67）。见 [`delta-d1-a.md`](delta-d1-a.md) |

<!-- entry limitations-scope 3511 -->
| 多个客户端的分块请求语义（DELTA-D1-B） | nginx 函数模型，默认的请求缓冲。只有执行模型与事实，没有“无失步”或“所有正文一致”的结论（DELTA-O70）。对应定理限于源站已读完的请求，并以分块内容短于 $2^{63}$ 字节为条件（DELTA-O41）。关闭 `proxy_request_buffering` 时代理可以边读边以分块写出，不在模型内。正文被拒绝与 trailer 非空的实例见 DELTA-D2-A。机制前提 `PoolView.Alone`。见 [`delta-d1-b.md`](delta-d1-b.md) |
| 任意外部输入的整链语义（DELTA-D2-A） | nginx 函数模型，默认的请求缓冲，源站是最小角色。只有执行模型与事实，没有“无失步”的结论（DELTA-O70）。任意客户端不能直接代入 HF-X 的客户端执行，SD 2.2 接口用另一种客户端连接承载（[DELTA-O72-A](delta-o72-a.md)）。`what_meant` 的 `Fact` 只是区间一致；`used_for` 只返回第一条使用记录，全部使用关系是 `OuterClient.uses`。代理看到客户端关闭没有单独的记录。从源站对回字节以分块内容短于 $2^{63}$ 字节为条件（DELTA-O41）。机制前提 `PoolView.Alone`。见 [`delta-d2-a.md`](delta-d2-a.md) |
| 任意发送客户端的接口（DELTA-O72-A） | 只说明 SD 2.2 接口能够表达，没有证明任何执行满足 `Registers22`（DELTA-O72-B）。请求边界不适用不等于安全。读出的是一个时刻的连接，时刻之间的先后没有陈述。客户端自己数错消息并因此错误使用响应，也是归属违反；起点不对齐本身不是（DELTA-O80 的裁决）。见 [`delta-o72-a.md`](delta-o72-a.md) |
| 后续上游连接、多次尝试与重试（DELTA-D2-B） | nginx 函数模型，单个源站地址，重试指令取默认值，源站是最小角色。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。重试规则是源码的人工转写。这个模型的状态不记录失败的具体原因，并有两处已知的过近似：`POST` 等方法已开始写出但没有写成一个字节时，以及客户端连接已出错时，仍允许重试；因此它的执行的存在性不能直接证明程序执行可达。D2-C2-A 的一层消除了这两处（DELTA-O77，当前模型内关闭）。源站提前响应、不读完正文与挂起见下一行。“至多被源站读完一次”限于 `POST`、`LOCK`、`PATCH`，以 `Sendable` 为前提。多个地址或其他重试指令不适用。机制前提 `PoolView.Alone`。见 [`delta-d2-b.md`](delta-d2-b.md) |
| 源站处理与请求生命周期（DELTA-D2-C1） | nginx 函数模型，源站是 `return 200` 或静态文件配置，单个源站地址。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。处理程序不使用正文内容、没有异步挂起，依据是源码的人工阅读；Node.js、Tomcat 与其他应用不适用（DELTA-O83、O48）。模型没有时钟，源码中丢弃正文的时限没有表达，所以“可以停任意多步”不能直接搬到程序上。静态文件怎样决定响应见 DELTA-O84 一行，两个源站角色的结论不能互相替代。当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质；两种源站配置都是如此。源站产生响应时请求已开始到达，不能代替 SD 2.2 的 `Soon_at` 判断。对应尝试的定理以 `Sendable` 为前提。机制前提 `PoolView.Alone`。见 [`delta-d2-c1.md`](delta-d2-c1.md) |
| 上游响应的事务对应（DELTA-O73-A） | nginx 函数模型，nginx 源站，单个源站地址。只说响应的位置与归属，不是无失步的结论（DELTA-O73-B），也不说客户端怎样切分收到的字节（DELTA-O72-B）。前提是已发出的请求中分块到达的正文短于 $2^{63}$ 字节（DELTA-O41），以及机制前提 `PoolView.Alone`。限于已建模执行：响应生成与部分写出之间的交互没有完全覆盖（DELTA-O96），不能据此断言真实程序的所有响应历史都有同样的对应。见 [`delta-o73-a.md`](delta-o73-a.md) |
| 传输、重试与关闭（DELTA-D2-C2-A） | nginx 函数模型，单个源站地址，重试、客户端离开与计时器的指令取默认值。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。重试判断、察觉客户端离开和计时器的设置位置是源码的人工转写。没有时钟：计时器设置以后随时可以触发，不能排除只因时长才不可能的次序（DELTA-O90）。路径失败包含拒绝连接与传输超时，不再细分；记录的失败原因只满足模型规定的条件：超时只要求计时器已设置，头部无效只要求有没用过的字节、没有证明它们确实无效，nginx 自己的问题没有条件。旧执行中只证明一类在新的一层中存在（`TcpLift.lift`、`TcpWhen.lift_at`）。D2-B 与 D2-C1 的实例属于这一类，但其中失败的原因只能是路径失败，不代表源站关闭缓存连接的情形（[DELTA-O91](delta-o91.md)）；其余旧实例没有核对，引用时须注明属于旧模型（DELTA-O92）。机制前提 `PoolView.Alone`。见 [`delta-d2-c2-a.md`](delta-d2-c2-a.md) |
| 异常生命周期与计时器（DELTA-D2-C2-B、DELTA-O90） | nginx 函数模型，单个源站地址，指令取默认值，重载前后配置相同。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。退出规则、分配失败的去向、计时器的默认值与处理次序是源码的人工转写。模型不要求 nginx 先读取已到达的内容再处理超时，也没有证明到期的计时器最终会处理、退出或释放最终会完成。旧执行中的原始超时原因与时间次序没有普遍证明在默认时长下可达。当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。这项限制适用于 `return 200` 与静态文件两个源站角色。时间与次数上限见下一行。HAProxy 的重载、退出与分配失败没有建模（COV-44）。见 [`delta-d2-c2-b.md`](delta-d2-c2-b.md) |
| 连接的时间与次数上限（DELTA-O93） | nginx 函数模型，范围同上一行，默认配置或只改变这些数值的配置。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。规则是源码的人工转写。客户端连接的年龄与次数只在选择 `location` 时检查，写在 `server` 一级的 `return` 不经过它，不在范围内。年龄不是连接寿命的上限。响应完成以前丢弃正文没有总时间上限。延迟关闭假设系统时间与单调时钟同步前进。`worker_connections` 没有表达。可达实例中次数上限取 1，没有构造在 1000 次或 1 小时处到达上限的执行；没有证明当前请求最终完成或连接最终关闭。缓存满时关闭哪一条、取用时选哪一条由下一行规定。旧执行的迁移定理要求建立过的上游连接总数不超过缓存容量，这是充分条件，不是部署的限制。见 [`delta-o93.md`](delta-o93.md) |
| 缓存连接的淘汰与选择（DELTA-O95） | nginx 函数模型，范围同上一行，只有单个源站地址与单个 `location`；有多个地址时取用的不一定是头部。只有执行模型与事实，没有“无失步”的结论（DELTA-O73、O70）。规则是源码的人工转写。淘汰与放入是两步，源码中是一次调用。没有证明空闲连接最终关闭，也没有证明归还最终完成。有空闲连接却另外新建的旧执行不再是可达实例。HAProxy 的空闲连接管理没有建模。见 [`delta-o95.md`](delta-o95.md) |
| 其余旧实例在最新模型中的核对（DELTA-O92） | nginx 函数模型，范围同上一行。除 `OldEnd.end_by_timer` 外，新执行都在时刻 0：只说明规则、上限与缓存次序不排除这些次序，不说明步骤之间可以经过多久，关闭的原因只记为“其他”。客户端 0 的连接在归还上游连接以后关闭，在给定的计时器顺序下可以排除保持连接超时；连接资源不足只是候选原因，没有建模，也没有证明可达。`TryTwo.retry_beside`、`ServeTwo.serve_beside` 与 `TcpTwo`、`LifeTwo`、`CapTwo` 的实例没有迁移到最新模型，作为最新模型中的存在性证据引用以前须先补齐迁移证明。不是全部旧执行都能进入（`OldOne.one_kept` 的前提，其中至多一条上游连接）。程序中的可达性没有机器检查的证明 |
| nginx 默认配置语义的覆盖审查（DELTA-D2-FINAL） | 行为清单由人工阅读得到，没有机器检查它完整。两个 nginx 源站角色都没有覆盖所有响应生成与部分写出之间的交互（DELTA-O96），相关定理仅适用于已建模执行。“扩大执行集合不削弱全称结论”以实际执行都有对应的模型执行为前提，这一前提没有整体成立（DELTA-O96、IV-O606）。模型有十五项比程序宽：模型内的存在性可以直接引用，说到实现可达或基线 NO 以前须逐项核对。系统时间被调整的执行不在含时间上限的两层中，全称结论宜在更宽的一层证明。见 [`delta-d2-final.md`](delta-d2-final.md) |

<!-- entry limitations-scope 3512 -->
| 多个客户端共享上游连接的执行语义（DELTA-V） | nginx 函数模型，HTTP/1.1，不含错误页（见上一行）、分块的上游请求与升级；HAProxy 没有做。`PoolView.Alone` 与 C 程序的对应来自源码阅读。客户端按严格文法发请求。没有失步与 `Registers` 的结论限于 `PoolWide.Fit_any`：客户端连接上的消息文本说明连接保持（没有从基线推出），SD 2.1 一侧的服务器等级取 `Must`；对代理写给源站的请求没有要求。跨客户端归属的结论（`PoolApart.pool_apart`）不需要这两项，但只说归属，不说边界一致，也不给出 `Registers`。实际取材是模型的取材，不是 C 程序内存中的取材；nginx 重写的头部字段允许取自头部的任何位置；只决定读多远的字节不算取材。单客户端的嵌入是单向的，连接建立之前源站的状态不要求相同。见 [`delta-v.md`](delta-v.md) 第四至第六节 |

<!-- entry limitations-scope 3512 -->
| nginx 静态文件源站怎样决定响应（DELTA-O84） | nginx 1.31.10 与自带的 `conf/nginx.conf`，函数模型，源码的人工转写。只有源站自己的执行，没有接入联合执行（DELTA-O94），没有“无失步”的结论。与 RFC 9110 的对照以两边对标签与日期的读取一致为前提；多段、后缀范围与 `If-Range` 没有一般的对照定理。日期的解析、错误页的文字与路径对应的文件是参数。当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。HTTP/0.9 不在模型内。见 [`delta-o84.md`](delta-o84.md) |
| 静态文件源站的独立角色接口（DELTA-O94-A） | 只有源站一侧与接口，没有接入 HAProxy（O94-B，在 D3），没有“无失步”的结论。O84 的执行要进入这个角色，处理程序给出的响应与格式正确的响应必须是同一个（`NgxFileRole.Tied`）。`Service.family` 只说明多个源站执行能够共同存在，没有证明某个具体代理能够产生它们。接口假定源站的连接互不等待；传输层、定时器与工作进程退出不在其中。当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。见 [`delta-o94-a.md`](delta-o94-a.md) |
| HAProxy 的独立角色与共享连接池（DELTA-D3-A） | HAProxy 3.5.0 的函数模型，默认配置，一个 `server`，客户端与上游都是 HTTP/1.1。规则是源码的人工转写，有六项近似使模型的执行多于程序的执行，所以模型中存在某个执行不能直接说明程序可达。只有执行模型与 HAProxy 自己的配对，没有“无失步”的结论，也没有与任何源站联合。不含边收边发、分块或以关闭定界的响应、超时、重载与退出。见 [`delta-d3-a.md`](delta-d3-a.md) |
| HAProxy 与 nginx 静态文件源站的联合执行（DELTA-D3-B） | 两个函数模型的联合执行，范围是 DELTA-D3-A 与 DELTA-O84 的交集。当前模型尚未覆盖所有响应生成与部分写出之间的交互（DELTA-O96），边收边发的响应由 DELTA-O97 补充；相关定理仅适用于已建模执行。HAProxy 没有时钟，客户端一侧没有传输。请求编号取自 HAProxy 对客户端输入的解析记录。响应的归属以 `ReqAgree.Contracts`、`HapFileFacts.Texts` 与 `HapFileFacts.PairsAsMade` 为条件，最后一项是未证明的安全问题，并且只说到 HAProxy 写给客户端的响应。没有 SD 2.3 的登记实例：客户端声明的边界与多客户端组合接口都还缺，正文逐字节的取材见 DELTA-O97。见 [`delta-d3-b.md`](delta-d3-b.md) |
| HAProxy 边收边发的响应（DELTA-O97） | 函数模型，源码的人工转写。只含由长度、无正文的规则或连接关闭定界的最终响应，不含分块响应（DELTA-O102）。每次读写多少、何时放弃连接由模型任选，所以模型中的执行多于程序。以连接关闭定界的响应，正常结束与中途断开不能区分。正文来源只说位置与取值，不说它是对这个请求的正确回答；部分转发的响应不在公共事实中，原有的归属定理只适用于完整转发的响应。“写出”不等于客户端收到，后者归 DELTA-O98。见 [`delta-o97.md`](delta-o97.md) |

<!-- entry architecture-relations 7093 -->
| 客户端、nginx 代理与 nginx 源站的执行 → 没有 SD 2.0 失步（IV-XV） | 一般定理，域内任意历史，含未完成与中止的；函数模型 | `PairLined.no_desync_lined`、`PairSafe.pair_safe`、`WholeSafe.whole_safe`、`WholeSafe.whole_right`、`WholeSafe.whole_seen`、`WholeBound.whole_apart`、`ClientTold.octet_is`；见证 `WholeWit.whole_two` | 建立在 DELTA-II-C 的事实与 HF 的客户端之上；客户端的事实不使用 nginx 模型的常量，见 [`iv-xv.md`](iv-xv.md) |

<!-- entry architecture-relations 7094 -->
| 客户端、nginx 代理与 nginx 源站的执行 → `TRLink.JRun`，在 `ConnSide.conn_side` 接口上没有 SD 2.1 失步（IV-XVI） | 一般定理，域内历史的每个时刻；函数模型 | `ConnRun.conn_lawful`、`LinkRun.links_right`、`WholeLinks.whole_sd21`、`WholeLinks.whole_source`、`JobNo.job_answer`；见证 `LinkWit.link_two`、`LinkWit.link_wrong` | 建立在 IV-XV 的 `Lined` 与 SD-2.1-C 的 `TRLink` 之上；C 程序一层的来源未证明，与 `pledge1` 的对应见 IV-XVIII，见 [`iv-xvi.md`](iv-xvi.md) |

<!-- entry architecture-relations 7095 -->
| nginx 代理与可以拒绝的 nginx 源站的执行 → 没有 SD 2.0 失步（IV-XVII） | 一般定理，任意历史，含拒绝与随后的关闭；函数模型；不含客户端 | `RefusedLined.refused_lined`、`RefusedLined.refused_safe`；见证 `RefusedWit.refused_told`、`RefusedWit.refused_sharp` | 建立在 DELTA-III-B 的 `Refused.refusing_origin` 与 IV-XV 的 `PairLined.Lined` 之上，见 [`iv-xvii.md`](iv-xvii.md) |

<!-- entry architecture-relations 7096 -->
| `ConnSide.conn_side` 的裁决 ↔ `TRLinks.pledge1` 的裁决（IV-XVIII） | 一般定理，两个接口都能表达的连接（`Same_seen`，含 `ss_loose`）；nginx + nginx 的实例还要求交换满足 `Closed_out` 完成条件；不含流式执行 | `PledgeSame.same_verdict`、`OverConn.over_expressed`、`OverLink.same_relay`；nginx + nginx 的实例 `OverHops.ngx_hops`；见证 `OverHops.hops_two` | 建立在 IV-XVI 的 `ConnSide` 与 SD-2.1-C 的 `TRLinks`、`TRRelay` 之上；通用部分不使用实现的常量，见 [`iv-xviii.md`](iv-xviii.md) |

<!-- entry architecture-relations 7097 -->
| 客户端、nginx 代理与 nginx 源站的执行，两个 nginx 都可以拒绝 → 没有 SD 2.0 失步（IV-XIX） | 一般定理，任意历史，含拒绝与随后的关闭；函数模型 | `WideTwin.twins`、`WideLined.wide_lined`、`WideWhole.both_safe`、`WideWhole.both_right`；见证 `WideFrontWit.refused_client`、`RefusedFrontWit.refused_front` | 建立在 DELTA-III-B 的 `BothRefuse.wide_proxy`、IV-XVII 的 `RefusedLined` 与 IV-XV 的客户端之上，见 [`iv-xix.md`](iv-xix.md) |

<!-- entry architecture-relations 7098 -->
| 客户端、nginx 代理与 nginx 源站的执行 → `TRLinks.pledge1` 上的 `TRLink.JRun`，没有 SD 2.1 失步（IV-XX） | 一般定理，域内历史的每个时刻，满足连接保持条件；函数模型 | `PartConn.conn_part`、`PartLink.one_quiet`、`PartWhole.ngx_link`、`PartWhole.ngx_link_part`；见证 `PartWit.part_two` | 建立在 IV-XVI 的登记与 SD-2.1-C 的 `TRLink`、`TRLinks` 之上，部分读取使用 `TRPart1`；通用部分不使用实现的常量，见 [`iv-xx.md`](iv-xx.md) |

<!-- entry architecture-relations 7099 -->
| nginx 代理的实际取材 → IV-XX 的登记，满足 `TRLinkReal.Registers`（IV-XXI） | 一般定理，域内历史的每个时刻，满足连接保持条件；函数模型 | `TakenFrom.wrote_in`、`TakenLink.took_taken`、`TakenLink.ngx_registers`、`SameInstance.same_instance`；见证 `TakenWit.taken_two` | 来源的定义不引用登记；建立在 IV-XX 的执行与 SD 研究线的 `TRLinkReal` 之上，C 程序一层未证明，见 [`iv-xxi.md`](iv-xxi.md) |

<!-- entry architecture-relations 7101 -->
| 一条连接上的源站保证与代理保证（DELTA-IV-B1）＋连接借用规则 → 多个客户端的归属（IV-XXII） | 充分且必要，与实现无关 | `PoolSource.whole_exact`、`PoolRight.ledger_exact`；实例 `PoolNgx.ngx_pool_exact`、`PoolNode.node_pool_quiet` | 建立在 SD 研究线的 `TRMany` 与 `implementations/models/source/` 之上；归属的对象是（客户端连接，请求次序），见 [`iv-xxii.md`](iv-xxii.md) |

<!-- entry architecture-relations 7103 -->
| 客户端、nginx 代理与 nginx 源站的执行，两个 nginx 都可以拒绝 → `TRPart1` 上的 `TRLink.JRun`，没有 SD 2.1 失步，没有 `Real_desync`（IV-XXIV） | 一般定理，域内历史的每个时刻，满足连接保持条件；函数模型 | `RefuseRun.sw_quiet`、`RefuseConn.conn_refused`、`RefuseNgx.both_link`、`RefuseTaken.both_registers`；见证 `RefuseWit.proxy_refuses`、`RefuseWit.origin_refuses`、`RefuseTakenWit.own_page_real`、`RefuseTakenWit.passed_page_real` | 建立在 IV-XIX 的事实、IV-XX 的 `PartConn` 与 `PartLink` 之上；`RefuseRun` 不使用实现的常量，见 [`iv-xxiv.md`](iv-xxiv.md) |

<!-- entry architecture-relations 7104 -->
| 单客户端整条链路的执行（IV-XV）→ 多客户端执行模型 → `TRMany` 上的 `TRLink.JRun`（DELTA-V） | 前一步无前提；后一步在 `PoolWide.Fit_any` 内；函数模型 | `PoolOne.one_client`、`PoolGive.given`、`PoolSeen.pool_sd21`、`PoolTaken.pool_registers`、`PoolWide.wide_whole`、`PoolApart.pool_apart`；见证 `PoolTwo.two_clients`、`PoolTakenWit.two_taken` | 建立在 `PoolView` 与 SD 研究线的 `TRMany` 之上；`PoolLink` 不使用实现的常量，见 [`delta-v.md`](delta-v.md) |

<!-- entry architecture-relations 7105 -->
| 多客户端执行模型（DELTA-V）→ 含拒绝的多客户端执行（DELTA-D1-A） | 嵌入无前提，状态相同；去掉拒绝后回到原模型，前提 `No_nine`；函数模型 | `RefuseWorld.phist_wide`、`PoolRefuse.unrefused`；见证 `RefuseTwo.beside_a_refusal`、`RefuseTwo.refused_by_origin` | 代理用 `NgxProxyWide.pwide`，源站用 `NgxRefuse.wide`，没有新的程序规则；不接 SD，见 [`delta-d1-a.md`](delta-d1-a.md) |

<!-- entry architecture-relations 7105 -->
| 含拒绝的多客户端执行（DELTA-D1-A）→ 含客户端分块请求的多客户端执行（DELTA-D1-B） | 嵌入无前提，状态相同；新的步骤只在代理的客户端一侧，以 `Sendable` 为前提；函数模型 | `ChunkWorld.phist_chunks`、`ChunkWorld.new_is_proxy`；见证 `ChunkTwo.chunks_beside` | 代理用 `NgxProxyChunk.pbody`，源站用 `NgxChunk.body_step`，没有新的程序规则；不接 SD，见 [`delta-d1-b.md`](delta-d1-b.md) |
| 含客户端分块请求的多客户端执行（DELTA-D1-B）→ 任意客户端的多客户端执行（DELTA-D2-A） | 嵌入无前提，代理与源站的状态相同，客户端的发送、接收、自述与使用相同；函数模型 | `OuterWorld.strict_outer`、`OuterFacts.strict_means`；见证 `OuterTwo.outside_beside`、`OuterTwo.loose_through` | 代理与源站没有新的步骤；不接 SD，见 [`delta-d2-a.md`](delta-d2-a.md) |
| 任意客户端的多客户端执行（DELTA-D2-A）→ SD 2.2 的客户端连接（DELTA-O72-A） | 每个客户端、每个时刻都能读出一条连接；请求的编号与使用归属和双方记录相同；函数模型 | `OuterSeen.seen_run`、`OuterSeen.asks_seen`、`OuterSeen.takes_seen`、`OuterSeen.vague_seen`；见证 `OuterSeenWit.seen_beside` | 只到一个时刻的客户端连接，没有证明 `Registers22`（DELTA-O72-B），见 [`delta-o72-a.md`](delta-o72-a.md) |
| 任意客户端的多客户端执行（DELTA-D2-A）→ 每个请求的各次尝试（DELTA-D2-B） | 无前提，执行不变，只增加记录；函数模型 | `TryBook.run_trun`、`TryFacts.world_book`、`TryFacts.book_grows`；见证 `TryTwo.retry_beside` | 没有新的步骤；重试判断 `TryRule.again` 不使用模型；不接 SD，见 [`delta-d2-b.md`](delta-d2-b.md) |
| 任意客户端的多客户端执行（DELTA-D2-A）→ 源站在每个时刻的读取与回答（DELTA-D2-C1） | 无前提，执行不变；与尝试的对应以 `Sendable` 为前提；函数模型 | `ServeJoint.one_moves`、`ServeJoint.handled`、`ServeJoint.made_for`；见证 `ServeTwo.serve_beside` | 没有新的步骤；`NgxServe.reading_of` 不使用代理与客户端；不接 SD，见 [`delta-d2-c1.md`](delta-d2-c1.md) |
| 任意客户端的多客户端执行（DELTA-D2-A）→ 每条上游连接两端的响应对应（DELTA-O73-A） | `Of_sent … Small_chunks`；函数模型 | `UpTurn.turn_all`、`UpOuter.responses_same`、`UpOuter.outer_agree`；见证 `UpOuter.late_unread` | 没有新的步骤；不使用 HAProxy 的定义、客户端的文法与接收规则；不接 SD，见 [`delta-o73-a.md`](delta-o73-a.md) |
| 传输与观察的一层（DELTA-D2-C2-A）→ 任意客户端的多客户端执行（DELTA-D2-A） | 无前提，状态相同；反方向只对最后状态没有察觉过结束的执行成立；函数模型 | `TcpWorld.lay_under`、`TcpLift.lift`、`TcpWhen.lift_at`；见证 `TcpTwo.two_rules`、`TcpTwo.half_closed`、`TcpTwo.timer_race`、`TcpOld.retry_there`、`TcpOld.serve_there` | 程序没有新的步骤，只增加到达、路径失败、空的写出调用与察觉；重试判断 `TcpWorld.decide` 不使用模型的步骤；不接 SD，见 [`delta-d2-c2-a.md`](delta-d2-c2-a.md) |
| 有 worker 与时钟的一层（DELTA-D2-C2-B）→ 传输与观察的一层（DELTA-D2-C2-A） | 无前提，状态相同；反方向对每个执行成立，但时间停在 0，超时记录改写为 nginx 自己的问题，不保留原始超时原因；函数模型 | `LifeWorld.life_under`、`LifeOld.timeless`、`LifeOld.timeless_same`；见证 `LifeTwo.late_answer`、`LifeTwo.part_answer`、`LifeTwo.reload_beside`、`LifeTwo.killed_beside` | 程序没有新的步骤；计时器的设置规则 `LifeWorld.Reset` 不使用模型的步骤；不接 SD，见 [`delta-d2-c2-b.md`](delta-d2-c2-b.md) |

<!-- entry architecture-relations 7105 -->
| 静态文件源站的执行（DELTA-O84）→ nginx 源站对任意处理程序的执行（DELTA-D2-C1） | 无前提：每个执行都满足客户端一侧的规则；没有走到“先选定错误页、再发现正文格式错误”的执行，也是 D2-C1 的执行；函数模型 | `NgxFileRun.file_client`、`NgxFileRun.plain_old`；见证 `NgxFileTwo.page_405` | 反方向不成立，见 [`delta-o84.md`](delta-o84.md) |
| 任何使用静态文件源站的系统 → 源站自己的执行（DELTA-O94-A） | 系统满足 `Service.Hosted`：投影的初态是源站的初态；每一步或者只延伸输入，或者是源站按自己的规则在一条连接上走一步，只读取已送到的部分，其他连接不变；函数模型 | `Service.host_hist`、`NgxFileRole.hosted_record`；见证 `NgxFileRoleTwo.three_at_once` | 反方向：源站的任意若干执行可以同时出现（`Service.family`），但不说明某个具体代理会这样使用它，见 [`delta-o94-a.md`](delta-o94-a.md) |
| HAProxy 的多客户端执行（DELTA-D3-A）→ 单连接的 HAProxy（DELTA-I） | 每个程序步骤都是单连接模型在一个客户端与一条上游连接上的一步。一个客户端与一条连接只与对方往来时，两者的执行就是单连接模型的执行，不论旁边发生什么；函数模型 | `HapPoolTwo.alone_run`；见证 `HapPoolTwo.two_clients` | 反方向不成立：单连接模型允许空闲时收到过字节的连接继续使用，见 [`delta-d3-a.md`](delta-d3-a.md) |
| HAProxy 与静态文件源站的联合执行（DELTA-D3-B）→ 各自的执行（DELTA-D3-A、DELTA-O94-A） | 从任何一边看，都是那一边单独的一个执行，两边已有的定理直接适用；函数模型 | `HapFileWorld.joint_hap`、`HapFileWorld.joint_srv`、`HapFileWorld.joint_hosts`；见证 `HapFileTwo.shared_then_closed` | 反方向没有说明：两边各自的任意执行不一定能配成一个联合执行，见 [`delta-d3-b.md`](delta-d3-b.md) |
| HAProxy 边收边发的执行（DELTA-O97）→ 连接池与联合执行（DELTA-D3-A、DELTA-D3-B） | 去掉正在读取与写出的部分，就是原有的执行，对每个时刻成立的定理仍可使用；原有的每个执行也都在其中；函数模型 | `HapFlow.pool_sees`、`HapFlow.pool_under`、`HapFlow.pool_in`、`HapFlowWorld.under_hist`、`HapFlowWorld.joint_in`；见证 `HapFlowServe.sent_on` | 原有的定理不谈正在转发或中途断开的响应，见 [`delta-o97.md`](delta-o97.md) |

<!-- entry guide-concepts 6026 -->
| 各自数出的归属 | [`iv-xv.md`](iv-xv.md) | 客户端只用自己的计数决定响应属于哪个请求，代理用自己的记录。两者相同是定理，不能由一方继承另一方的结果 |

<!-- entry guide-concepts 6027 -->
| 取材的登记 | [`iv-xvi.md`](iv-xvi.md) | 写出一个八位组时，从上游缓冲区实际取走了哪些八位组。登记可以是错的，登记正确是定理，不是执行的条件 |

<!-- entry guide-concepts 6030 -->
| 借用记录 | [`delta-v.md`](delta-v.md) | 从连接的借出、归还、关闭读出，不看模型旁注的归属。它确定归属是定理 |

<!-- entry guide-concepts 6031 -->
| 响应由谁产生 | [`delta-d1-a.md`](delta-d1-a.md) | 代理自产，或者由某条连接上的第几个响应产生。由写出响应的那一步记下，不看错误页的内容；还没有响应时，没有产生者 |

<!-- entry guide-concepts 6031 -->
| 四处正文 | [`delta-d1-b.md`](delta-d1-b.md) | 客户端发送的、代理读到并解码的、代理写出的、源站读到的，各由自己的记录读出。它们相符是定理，上游的格式不能由客户端的格式推断 |

<!-- entry guide-paths 8435 -->
- [`iv-xv.md`](iv-xv.md)：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步。先读第一节的前提与第五节的覆盖表。代码先读 `implementations/pair/PairLined.v` 的 `Lined`，再读 `ClientRun.v` 的 `wstep` 与 `client_facts`，然后读 `WholeSafe.v` 开头的说明，最后读 `WholeWit.v`。

<!-- entry guide-paths 8436 -->
- [`iv-xvi.md`](iv-xvi.md)：nginx 接 nginx 迁移到 SD 2.1。先读第三节（来源登记为什么不是假设）与第四节（为什么没有使用 `pledge1`）。代码先读 `ConnSide.v` 的 `conn_side`，再读 `LinkRun.v` 的 `Chained`、`ConnDrawn.v` 的 `drawn`，最后读 `WholeLinks.v`。

<!-- entry guide-paths 8437 -->
- [`iv-xvii.md`](iv-xvii.md)：源站拒绝请求之后的 SD 2.0 判定。先读第二节（见证里保留的事实）与第四节（没有包括什么）。代码先读 `RefusedWit.v` 的 `refused_told`，再读 `RefusedLined.v` 的 `refused_lined`，最后读 `RefusedFacts.v` 的 `tail_reads`。

<!-- entry guide-paths 8438 -->
- [`iv-xviii.md`](iv-xviii.md)：流式接口与正式接口的对应。先读第一节的条件与第四节（没有证明的）。代码先读 `PledgeSame.v` 的 `Same_seen` 与 `same_verdict`，再读 `OverHops.v`；拒绝响应的归属读 `RefusedStood.v`。

<!-- entry guide-paths 8439 -->
- [`iv-xix.md`](iv-xix.md)：两个 nginx 都可以拒绝请求。先读第一节的四个问题与第五节（没有证明的）。代码先读 `WideTwin.v` 的 `twins`，再读 `WideWhole.v` 开头的说明，最后读 `WideFrontWit.v`。

<!-- entry guide-paths 8440 -->
- [`iv-xx.md`](iv-xx.md)：nginx + nginx 在任意时刻的正式 SD 2.1 结论。先读第一节的四个问题与第五节（没有证明的）。代码先读 `PartLink.v` 的 `Rightly` 与 `one_quiet`，再读 `PartWhole.v` 的 `Kept` 与 `ngx_link`，最后读 `PartWit.v`。

<!-- entry guide-paths 8441 -->
- [`iv-xxi.md`](iv-xxi.md)：nginx + nginx 的实际取材都在登记之内。先读第二节（来源的定义）与第六节（没有证明的）。代码先读 `TakenFrom.v` 的 `wrote`，再读 `TakenLink.v` 的 `real_took` 与 `registers_seen`，最后读 `SameHead.v` 的 `Framed_by`。

<!-- entry guide-paths 8442 -->
- [`iv-xxii.md`](iv-xxii.md)：多个客户端共用上游连接。先读开头的两部分保证与第三节，再读第五节（登记的覆盖方向）与第七节（没有证明的）。代码先读 `PoolSource.v` 与 `PoolRight.v`，两者都不涉及实现；再读 `PoolView.v` 的 `mrun`。

<!-- entry guide-paths 8444 -->
- [`iv-xxiv.md`](iv-xxiv.md)：两个 nginx 的拒绝执行迁移到 SD 2.1。先读第二节（规则 `refusing`）与第五节（没有说什么）。代码先读 `RefuseRun.v` 开头的说明，再读 `RefuseConn.v` 的 `conn_refused`、`RefuseNgx.v` 的 `both_link`、`RefuseTaken.v` 的 `both_registers`，最后读 `RefuseWit.v` 与 `RefuseTakenWit.v`。

<!-- entry guide-paths 8445 -->
- [`delta-v.md`](delta-v.md)：多个客户端共享上游连接的执行语义。先读第二节与第四节。代码先读 `PoolWorld.v` 的 `pstep_w`，再读 `PoolLoans.v` 的 `deals` 与 `loans_requests`，最后读 `PoolGive.v`、`PoolSeen.v` 的 `Fit` 与 `Joint_sd`、`PoolTaken.v` 的 `pool_real`。

<!-- entry guide-paths 8446 -->
- [`delta-d1-a.md`](delta-d1-a.md)：多个客户端共享连接时的拒绝。先读第一节与第四节。代码先读 `RefuseWorld.v` 的 `pstep_r` 与 `made_by`，再读 `RefuseFacts.v` 的 `gives`，最后读 `RefuseTwo.v` 的两个定理陈述。

<!-- entry guide-paths 8446 -->
- [`delta-d1-b.md`](delta-d1-b.md)：多个客户端的分块请求。先读第一节与第七节。代码先读 `ChunkWorld.v` 的 `pstep_c` 与 `Sendable`，再读 `ChunkFacts.v` 的 `one_body` 与 `mid_body`，最后读 `ChunkTwo.v` 的定理陈述。
- [`delta-o72-a.md`](delta-o72-a.md)：发送任意字节的客户端怎样用 SD 2.2 裁决。先读第二、三节，再读第六节。代码先读 `implementations/models/attribution/OuterConn.v`，再读 `implementations/whole/OuterSeen.v`。

<!-- entry guide-paths 8446 -->
- [`delta-o84.md`](delta-o84.md)：nginx 源站怎样为文件请求选择响应。先读第三节与第五节。代码先读 `NgxFile.v` 的 `conds`、`ranges` 与 `reply`，再读 `NgxFileRun.v` 的 `fstep`，最后读 `NgxFileRfc.v` 的 `verdicts`。
- [`delta-o94-a.md`](delta-o94-a.md)：怎样把静态文件源站作为独立组件放进一个系统。先读第二节的接口与第六节的限制。代码先读 `Service.v` 的 `svc_step` 与 `Hosted`，再读 `NgxFileRole.v` 的 `why` 与 `tells`。
- [`delta-d3-a.md`](delta-d3-a.md)：HAProxy 怎样在多个客户端之间共用上游连接。先读第三节的规则与第七节的限制。代码先读 `HapPool.v` 的 `turn` 与 `mstep`，再读 `HapPoolLine.v` 末尾的定理与 `HapPoolFacts.v` 的 `m_says`。
- [`delta-d3-b.md`](delta-d3-b.md)：两个程序怎样放进同一个执行，以及源站的请求怎样对回客户端。先读第二节的七项回答与第六节的 SD 2.3 清单。代码先读 `HapFileWorld.v` 的 `Hap_law` 与 `Srv_law`，再读 `HapFileFacts.v` 的文件头与 `HapFileTwo.v` 的 `Shared`。
- [`delta-o97.md`](delta-o97.md)：响应没有收完就转发时，各方的状态是什么。先读第二节的六项要求与第三节，后者说明哪些旧定理可以沿用。代码先读 `HapFlow.v` 的文件头与 `fstep`，再读 `HapFlowSays.v` 的文件头与 `HapFlowTwo.v` 的 `part_then_whole`。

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

<!-- entry theorems-lines 3630 -->

## nginx 接 nginx 的 SD 2.1 结论 IV-XVI（IV1245–IV1261）

见 [`iv-xvi.md`](iv-xvi.md)。执行域与前提同 IV-XV；`WholeSafe.whole_safe` 仍是 SD 2.0 的裁决。这里的 SD 2.1 结论登记在流式执行的专用接口 `ConnSide.conn_side` 上，与 `TRLinks.pledge1` 的对应见 IV-XVIII。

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

<!-- entry theorems-lines 3632 -->

## 两个 SD 2.1 接口的对应，与拒绝响应的归属 IV-XVIII（IV1268–IV1281）

见 [`iv-xviii.md`](iv-xviii.md)。只涉及两个接口都能表达的连接：nginx + nginx 的实例要求交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)，它允许请求的结尾已经确定而字节还没有读完，也不要求连接关闭。还没有写完的执行见 IV-XX；有字节不属于任何消息的执行[不在内](iv-xviii.md#loose)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PledgeSame.same_verdict`、`PledgeSame.lined_pledge` | `conn_side` 有失步当且仅当 `pledge1` 有失步；满足 `Lined` 与 `Firm` 时 `pledge1` 没有失步 | `PledgeSame.Same_seen`：两边所见相同，响应都已写完，没有不属于任何消息的到达字节（`ss_loose`） |
| `OneConn.talk_spoken`、`OverConn.over_expressed` | 一串已完成的交换是 `TRMade1.RRun` 的执行，与连接的事实所见相同 | `OneConn.Talk`、`OverConn.All_over`；不使用实现的常量 |
| `OverLink.same_relay` | 隔着代理时两个接口裁决相同，对任何来源登记成立 | 每条连接都满足 `Same_seen`，包括 `ss_loose` |
| `OverText.answered_exch`、`OverNgx.ngx_expressed` | nginx 写出的响应分为一串交换；客户端一侧与上游一侧的连接都有 `pledge1` 的执行 | 域内；`OverConn.Closed_out`、`OverText.Keeps` |
| `OverHops.ngx_hops` | nginx + nginx 的两跳，两个接口裁决相同，且没有失步 | 同上，两条连接的交换都满足 `Closed_out` 完成条件 |
| `OverWit.over_two`、`OverHops.hops_two` | 两次交换满足全部条件；来源登记错误时 `pledge1` 也判为失步 | 具体执行 |
| `RefusedStood.stood_put`、`RefusedStood.page_made` | 源站从自身状态得到的请求起点，就是代理写出它的位置；源站的每条响应都有来源请求 | 拒绝域 |
| `RefusedStood.all_lined`、`RefusedStood.all_core`、`RefusedStood.all_backed`、`RefusedStood.all_safe`、`RefusedStood.stood_adds` | 补上起点之后核心与 `Backed` 仍成立，没有 SD 2.0 失步；只增加响应的来源 | 拒绝域 |
| `RefusedStood.page_checked` | 把响应的一个字节算给另一个请求就构成失步 | 拒绝域；那个请求已写出至少一个字节 |

<!-- entry theorems-lines 3633 -->

## 两个 nginx 都可以拒绝请求 IV-XIX（IV1282–IV1311）

见 [`iv-xix.md`](iv-xix.md)。“拒绝域”指 `RefusedPassed.FDom`（只有源站可以拒绝）或 `WideWhole.BDom`（两边都可以）；另有两个 nginx 的函数合同。结论登记在 SD 2.0 下。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JoinLined.join_lined`、`FrontRun.front_joint` | 客户端的事实与两个服务器的事实合在一起仍满足 `Lined`；代理与源站的步骤可以是任意的 | 客户端逐条读到代理写出的响应 |
| `RefusedPassed.r_all_passed`、`RefusedPassed.r_reads_all` | 代理转发的错误页就是源站给那个请求的响应；客户端逐条读取，计数等于代理的编号 | 拒绝域 |
| `RefusedWhole.front_lined`、`RefusedWhole.front_safe`、`RefusedWhole.front_right`、`RefusedWhole.front_looked`、`RefusedWhole.front_checked` | 源站可以拒绝时整条链路没有失步，归属一致，每条响应都受检查 | 拒绝域 |
| `LineSeen.method_seen`、`LineSeen.never_nine` | nginx 的请求行解析在任何停下的地方都知道方法是不是 `HEAD`；带 `HTTP/` 版本的行不会读成 HTTP/0.9 | 请求行的形状 |
| `RefusalSeen.page_method`、`RefusalSeen.not_nine` | 代理的错误页按客户端写出的方法决定有没有正文；客户端的请求不会读成 HTTP/0.9 | 严格文法的请求 |
| `PageAfter.refuse_or`、`PageAfter.after_stays`、`PageAfter.wide_shows` | 代理的拒绝只增加一条完整的响应，之后没有新的请求与响应 | 代理的步骤 |
| `WideTwin.twins` | 每个代理可能拒绝的执行旁边，有一个代理不拒绝的执行，客户端、网络、源站相同 | 代理没有把请求读成 HTTP/0.9 |
| `WideLined.wide_lined`、`WideLined.wide_safe` | 上游连接与代理内部没有失步 | 同上，`WideLined.WDom` |
| `WidePassed.wide_reads` | 两边都可以拒绝时，客户端逐条读取，计数等于代理的编号 | 拒绝域 |
| `WideWhole.both_lined`、`WideWhole.both_core`、`WideWhole.both_backed`、`WideWhole.both_safe` | 两边都可以拒绝时整条链路没有失步，核心与 `Backed` 成立 | 拒绝域 |
| `WideWhole.both_right`、`WideWhole.both_looked`、`WideWhole.both_checked` | 归属一致；每条响应都有来源请求，把一个字节算给另一个请求就构成失步 | 拒绝域 |
| `RefusedFrontWit.refused_front`、`WideFrontWit.refused_client` | 源站拒绝与代理拒绝的见证 | 具体执行 |

<!-- entry theorems-lines 3634 -->

## nginx + nginx 在任意时刻的正式 SD 2.1 结论 IV-XX（IV1312–IV1329）

见 [`iv-xx.md`](iv-xx.md)。`TRPart1` 是 SD 2.1 在 HTTP/1.1 上的正式扩展接口。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PledgePart.part_blind` | 响应到齐之前的错误使用，`conn_side` 判为失步，但没有 `pledge1` 的执行与它所见相同 | 具体事实 |
| `PartRun.partly_run`、`PartSeen.part_quiet`、`PartFull.full_quiet` | 没有结束的连接是接口的执行；所见与事实相同时没有失步 | `PairLined.Lined`、`ConnSide.Firm`；不使用实现的常量 |
| `PartConn.conn_part` | 一条连接在任意时刻都有这样的执行，含读到一部分的响应 | 同上，`PartText.Keeps_part` |
| `PartNgx.near_so`、`PartNgx.ngx_part` | nginx + nginx 的两条连接都满足上一行 | 域内；`PartText.Keeps_part` |
| `PartLink.one_run`、`PartLink.one_record`、`PartLink.one_quiet`、`PartLink.one_source` | 两条连接合成一个 `TRLink.JRun`，登记齐全，没有失步，使用的字节都有正确来源 | `PartLink.Rightly`：中间一方取材与转发正确 |
| `PartWhole.ngx_rightly` | nginx 代理满足 `Rightly` | 域内 |
| `PartWhole.ngx_link`、`PartWhole.ngx_link_part` | 整条链路在任意时刻没有 SD 2.1 失步；前者在 `pledge1` 上，后者在 `TRPart1` 上 | 域内；`PartWhole.Kept` |
| `PartWit.part_two` | 第二个响应只到了一部分，客户端已在使用 | 具体执行 |

<!-- entry theorems-lines 3635 -->

## nginx + nginx 的实际取材都在登记之内 IV-XXI（IV1330–IV1343）

见 [`iv-xxi.md`](iv-xxi.md)。只在函数模型上；`TRLinkReal` 在真实程序上的证明尚未完成。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TakenFrom.wrote_all`、`TakenFrom.wrote_text` | 代理的每一步写出的每个字节都有来源说明，说明的文本就是写出的文本 | 代理的任意一步 |
| `TakenFrom.wrote_copy`、`TakenFrom.wrote_in` | 复制的字节与上游相同；每个来源都在这一步的登记里 | 同上 |
| `TakenLink.accounted`、`TakenLink.took_taken`、`TakenLink.real_before`、`TakenLink.real_later` | 整段执行里每个字节都有说明，来源都已登记；较早读入、较晚写出的也一样 | 任意历史 |
| `TakenLink.ngx_registers`、`TakenLink.ngx_registers_part` | 满足 `TRLinkReal.Registers`，实际取材下没有 SD 2.1 失步；前者在 `pledge1` 上，后者在 `TRPart1` 上 | 域内；`PartWhole.Kept` |
| `SameHead.px_framed`、`SameHead.wrote_row` | 正文的读法由同一条上游响应自己的头部得出 | 代理的任意执行 |
| `SameInstance.account_row`、`SameInstance.same_instance` | 客户端一条响应的任意两个字节，来源在同一条上游响应里，对应同一个头部 | 任意历史 |
| `TakenWit.taken_two` | 第二个响应的状态码确实取自源站为第二个请求生成的字节 | 具体执行 |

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

<!-- entry theorems-lines 3638 -->

## 两个 nginx 的拒绝执行迁移到 SD 2.1 IV-XXIV（IV1368–IV1395）

见 [`iv-xxiv.md`](iv-xxiv.md)。使用正式扩展接口 `TRPart1`；“拒绝域”指 `WideWhole.BDom`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefuseRun.refusing_solid` | 允许拒绝的读取规则满足接口的条件 | 原来的规则满足 |
| `RefuseRun.sw_prun`、`RefuseRun.got_so`、`RefuseRun.sw_quiet` | 把读完最后一个请求换成中途拒绝，仍是执行，没有失步的仍没有失步 | 响应是最终响应，之后没有读取 |
| `RefuseConn.conn_refused` | 含一次拒绝的连接是 `TRPart1.PRun` 的执行 | `PairLined.Lined`、`ConnSide.Firm`；除响应记录的格式外不提实现 |
| `RefuseTurn.near_turn`、`RefuseFirm.both_firm`、`RefuseSeen.near_seen` | nginx + nginx 的两条连接满足上一行 | 拒绝域 |
| `RefuseNgx.both_rightly` | 代理的逐步登记是正确的 | 拒绝域 |
| `RefuseNgx.both_link`、`RefuseNgx.both_verdicts` | 整条链路没有 SD 2.1 失步；与 SD 2.0 的裁决并列 | 拒绝域；`RefuseNgx.Kept_b` |
| `RefuseTaken.own_page`、`RefuseTaken.passed_page` | 自产错误页没有上游来源；由源站响应生成的响应确实取自源站的字节 | 拒绝域的历史 |
| `RefusePage.ann_text`、`RefusePage.self_step`、`RefusePage.self_page` | 自产响应逐字节的值来源；产生它的那一步与上游连接无关 | 拒绝域的历史 |
| `RefuseInstance.row_of`、`RefuseInstance.one_instance` | 实际取材落在登记的那一条上游响应里；一个响应的头部与正文出自同一条 | 拒绝域的历史 |
| `RefuseInstance.row_at_origin` | 那一条就是源站的一个响应；复制的字节与源站写出的相同 | 拒绝域 `BDom` |
| `RefuseTaken.both_registers` | 实际来源满足 `TRLinkReal.Registers`，没有 `Real_desync` | 拒绝域；`RefuseNgx.Kept_b` |
| `RefuseWit.proxy_refuses`、`RefuseWit.origin_refuses` | 代理拒绝与源站拒绝的见证 | 具体执行 |
| `RefuseTakenWit.own_page_real`、`RefuseTakenWit.passed_page_real` | 两种错误页实际取材的见证 | 具体执行 |

<!-- entry theorems-lines 3639 -->

## 多个客户端共享上游连接的执行语义 DELTA-V

见 [`delta-v.md`](delta-v.md)。nginx 代理与 nginx 源站的函数模型；机制前提 `PoolView.Alone`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PoolWorld.basic_all` | 每个程序各自是一次合法执行；一方收到的是对方所写的前一段 | `PoolWorld.phist_w` 的每个时刻 |
| `PoolLoans.pstep_deal`、`PoolLoans.book_right` | 代理的每一步对连接只有四类操作；每条连接上借出、归还、关闭的次序正确 | nginx 代理模型的多客户端执行 `PoolView.mrun` |
| `PoolLoans.loans_requests`、`PoolLoans.loan_response` | 第 j 次借用确定第 j 个上游请求为谁发出；客户端得到的响应取自为它的同一请求的那次借用 | 同上 |
| `PoolLoans.side_apart`、`PoolLoans.idle_apart` | 客户端一侧的步骤与关闭不改动上游连接；空闲上游连接的关闭不改动客户端 | 同上 |
| `PoolOne.one_client` | 单客户端整条链路的每个执行都逐个时刻嵌入 | 无另外条件；连接建立之前源站的状态不要求相同 |
| `PoolTwo.two_clients` | 两个客户端先后使用同一条上游连接，前一个的客户端连接在复用之前已关闭 | 具体执行 |
| `PoolLink.multi_run`、`PoolJoin.join_run` | 逐条连接的执行合成 `TRMany` 的执行 | 取材在使用前已到达，请求在代发前已提出；后一项用于 nginx，前提是 `PoolJoin.Client_seen`、`PoolJoin.Server_seen` |
| `PoolGive.given` | 上游请求的发出对象、每个输出字节在写出步骤中登记的取材位置与所属响应 | `PoolWorld.phist_w` |
| `PoolGive.handed` | 有一个登记齐全、账目正确的 SD 2.1 执行；没有失步当且仅当每条连接自身没有失步 | 每条连接自身的执行 `PoolJoin.Client_seen`、`PoolJoin.Server_seen` |
| `PoolSeen.client_seen`、`PoolSeen.server_seen` | 上一行的两个前提成立 | `PoolWorld.phist_w`；`PoolSeen.Fit` |
| `PoolSeen.pool_sd21`、`PoolSeen.used_source` | 有登记齐全、没有失步的联合执行；被使用的字节都有登记，登记的上游来源（可以没有）都属于同一客户端的同一请求 | 同上 |
| `PoolTaken.taken_drawn`、`PoolTaken.pool_registers` | 实际取材都在登记之内；`TRLinkReal.Registers` 五项成立 | 同上；取材按函数模型定义 |
| `PoolTaken.pool_real`、`PoolTaken.pool_whole` | 客户端实际使用的每个字节都有取材说明；凡取自上游的内容，其所有来源均对应同一客户端的同一请求（代理自产的字节可以没有上游来源）；没有实际失步 | 同上 |
| `PoolWide.wide_sd21`、`PoolWide.wide_registers`、`PoolWide.wide_real`、`PoolWide.wide_whole` | 同上四行，但不要求代理写给源站的请求符合严格文法，也不要求上游的消息文本保持连接 | `PoolWorld.phist_w`；`PoolWide.Fit_any` |
| `PoolApart.pool_apart`、`PoolApart.real_owner` | 同一份上游响应不会被两个客户端或两个请求用到；用到的内容由源站为同一客户端的同一请求产生。只说归属 | `PoolWorld.phist_w` 的每个执行；配置的上游名字能写进字段行 |
| `PoolWideWit.odd_strict` | 严格客户端推不出严格的上游请求 | 具体执行，模型配置的上游名字不是合法的 `Host` 值 |
| `PoolSeenWit.two_joint`、`PoolTakenWit.two_taken` | 双客户端实例满足 `Fit`，两个请求属于 `(0, 0)`、`(1, 0)`；两个客户端使用的状态码首字节都从同一条上游连接复制 | 具体执行 |

## 多个客户端的拒绝语义 DELTA-D1-A

见 [`delta-d1-a.md`](delta-d1-a.md)。nginx 代理与 nginx 源站的函数模型，两者都可以拒绝请求；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefuseWorld.phist_wide`、`RefuseWorld.step_kinds` | 旧执行原样嵌入；新模型的一步要么是旧步骤，要么是拒绝、丢弃或 HTTP/0.9 形式 | `PoolWorld.phist_w`；`RefuseWorld.phist_r` |
| `PoolRefuse.unrefused` | 去掉拒绝后仍是原来代理模型的执行，连接、上游请求与所属客户端相同 | 没有请求以 HTTP/0.9 形式读完（`PoolRefuse.No_nine`） |
| `PoolRefuse.refusal_apart`、`RefuseWorld.px_refusal`、`PoolRefuse.refused_for_good` | 代理拒绝给出一个完整的最终响应，没有上游来源，不影响连接与其他客户端；之后这个客户端不再得到连接与响应 | 拒绝的那一步 |
| `RefuseWorld.or_refusal`、`RefuseWorld.or_refused_for_good` | 源站拒绝给出这条连接的最后一个响应，之后不再读入请求 | 同上 |
| `RefuseWorld.or_refusal_of` | 被源站拒绝的是借出记录中同序号的那个客户端与请求 | 函数模型的契约、上游名字非空、`RefuseWorld.Passable`、`PoolRefuse.No_nine`，源站的请求不是 HTTP/0.9 形式 |
| `PoolRefuse.wide_loans`、`PoolRefuse.wide_from`、`PoolRefuse.wide_once` | 含拒绝时，借出记录仍确定上游请求为谁发出；响应来自为同一请求借用的连接，不会给两次 | 含拒绝的代理执行 |
| `RefuseWorld.made_known`、`RefuseWorld.made_one`、`RefuseWorld.made_for` | 每个最终响应恰好有一个产生者；来自连接的，是为同一请求的那次借用读到的 | `RefuseWorld.phist_r` 的每个时刻 |
| `RefuseFacts.answered_one`、`RefuseFacts.answered_stays`、`RefuseFacts.not_yet` | 每个事务至多一个响应与一个产生者，以后不变；等待响应头部时没有产生者 | 同上 |
| `RefuseFacts.gives_all`、`RefuseFacts.each_octet`、`RefuseFacts.refusal_own` | 写给客户端的每个字节都有来源说明；代理拒绝页的每个字节都是自产 | 同上；取材按函数模型定义 |
| `RefuseTwo.beside_a_refusal`、`RefuseTwo.refused_by_origin` | 代理拒绝一个客户端，另一个客户端照常复用连接；源站在共享连接上拒绝，代理转发错误页并关闭连接 | 具体执行 |

## 多个客户端的分块请求语义 DELTA-D1-B

见 [`delta-d1-b.md`](delta-d1-b.md)。nginx 代理与 nginx 源站的函数模型，默认的请求缓冲；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ChunkWorld.phist_chunks`、`ChunkWorld.step_kinds_c` | D1-A 的执行原样嵌入；新模型的一步要么是旧步骤，要么是分块步骤 | `RefuseWorld.phist_r`；`ChunkWorld.phist_c` |
| `ChunkWorld.new_is_proxy`、`ChunkWorld.no_origin_chunk` | 新的步骤只在代理的客户端一侧；源站从不进入分块读取 | 函数模型的契约、上游名字非空、`ChunkWorld.Sendable` |
| `ChunkWorld.sendable_sized`、`ChunkFacts.sendable_told` | `Sendable` 归结为分块内容短于 $2^{63}$ 字节，客户端每条消息的内容如此即可 | 配置的上游名字能写进字段行 |
| `PoolChunk.chunk_apart`、`PoolChunk.body_loans` | 读分块正文不改动连接、借出记录与其他客户端；借出记录仍确定上游请求为谁发出 | 代理的执行 |
| `ChunkFacts.client_read` | 代理读完的第 i 个请求就是客户端发出的第 i 个，起点、长度与内容相同 | 函数模型的契约 |
| `ChunkFacts.proxy_wrote`、`ChunkFacts.origin_read`、`ChunkFacts.one_body` | 上游请求是定长，没有 trailer；源站读完的请求对回借出记录、客户端、请求次序与内容 | 同 `new_is_proxy` |
| `ChunkFacts.mid_body`、`ChunkFacts.moment_body` | 正文未完时：已解码的内容与位置、是第几个请求；没有借用连接，没有写出；已有的最终响应由代理自产 | 函数模型的契约；任意时刻 |
| `ChunkFacts.each_octet_c` | 含分块的执行中，写给客户端的每个字节仍有自产、转发或改写的说明 | 任意执行；取材按函数模型定义 |
| `PoolChunk.stopped_unsent`、`PoolChunk.cut_unsent` | 停止或拒绝读取以后，这个请求永远不会有上游字节 | 代理的执行 |
| `ChunkTwo.chunks_beside`、`ChunkTwo.chunks_told` | 一个客户端停在分块正文中间，另一个完成分块交换并复用连接；上面的一般定理用在它的终点 | 具体执行 |
| `ChunkTwo.bad_beside` | 在同一个连接池上，又一个客户端的块长度不合法，代理以 400 拒绝，连接不变 | 代理一层的具体执行，不含客户端的规则 |

## 任意外部输入的整链语义 DELTA-D2-A

见 [`delta-d2-a.md`](delta-d2-a.md)。nginx 代理与 nginx 源站的函数模型，默认的请求缓冲；客户端可以发送任意字节；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `OuterClient.alike_step`、`OuterWorld.strict_outer` | D1-B 的执行原样嵌入，客户端的发送、接收、自述与使用相同 | `ChunkWorld.phist_c` |
| `OuterWorld.phist_shown`、`OuterWorld.outer_base` | 代理、连接池与源站的已有事实对任意客户端成立 | `OuterWorld.phist_o`，任意接收规则 |
| `OuterWorld.words_apart` | 更换每个客户端的自述与使用对象，代理与源站在每个时刻的状态不变 | 任意执行 |
| `OuterFacts.took_sent`、`OuterFacts.took_apart`、`OuterFacts.nine_last` | nginx 读到的请求各占客户端发送的一段字节，首尾相接，互不重叠；没有版本号的只能是最后一个 | 函数模型的契约；任意字节 |
| `OuterFacts.meant_is_read`、`OuterFacts.claim_is_read` | 双方从同一字节开始，客户端发出了自述的严格请求，则 nginx 读到的就是它（内容一致与严格合法是前提） | 同上；前后可以是任意字节 |
| `OuterFacts.said_one`、`OuterFacts.fact_keeps` | 客户端的自述与 nginx 的一个请求：区间一致、区间不符、没有说明，必居其一；区间一致以后不变。不表示内容或消息一致 | 无 |
| `OuterFacts.strict_means` | 严格客户端的自述就是 nginx 读到的请求，编号相同 | `ChunkWorld.phist_c` |
| `OuterFacts.three_names` | 源站读完的请求对回尝试、客户端、nginx 的请求次序与发送的字节，正文相同 | 函数模型的契约、上游名字非空、`ChunkWorld.Sendable` |
| `OuterFacts.at_hand`、`OuterFacts.answer_told`、`OuterFacts.use_said` | 正在读取的请求的起点与没有上游字节；响应的产生者；`used_for` 的结果有使用记录为依据（只取第一条，全部记录是 `OuterClient.uses`） | 任意时刻 |
| `OuterTwo.outside_beside` | 400、413 两类正文拒绝、trailer、没有版本号的请求、三种自述，与连接复用在同一个执行中 | 具体执行；块扩展长度任取足够大 |
| `OuterTwo.loose_through`、`OuterTwo.hundred_beside`、`OuterTwo.meant_else` | 不严格的请求到达源站；`100 Continue` 被用作中间响应；自述改变而程序状态不变 | 具体执行 |

## 任意发送客户端的接口适用性 DELTA-O72-A

见 [`delta-o72-a.md`](delta-o72-a.md)。只核对 SD 2.2 接口，没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `OuterConn.outer_lawful`、`OuterMany.outer_wider` | 没有文法的客户端连接满足 SD 2.2 对连接的全部要求 | 无 |
| `OuterConn.oside_desync` | 它的失步 ⇔ 请求边界、响应边界或使用归属出错 | 接口的执行 |
| `OuterConn.unmark_side`、`OuterConn.request_silent` | 去掉客户端的自述只去掉它写出的请求边界；没有自述时请求边界不适用 | 同上 |
| `OuterConn.in_step` | 客户端按代理的切分与归属使用响应时，响应方向没有失步，也没有未定，不论它发送了什么 | 同上 |
| `OuterMany.clients22_lawful`、`OuterMany.strict_same`、`OuterMany.outer_same` | 两种客户端可以并存，严格客户端的裁决逐字不变 | 无 |
| `OuterMany.mixed_exact`、`OuterMany.mixed_is`、`OuterMany.mixed_source` | 核心成立 ⇔ 没有失步；失步的全部来源；使用的字节落到具体的客户端与请求 | `JRun` 与 `Goods`；上游连接满足同样的要求 |
| `OuterMany.mixed_registers` | 登记为安全推出程序实际没有失步 | 程序满足 `Registers22`，没有为实现证明 |
| `OuterSeen.seen_run` | 联合执行中每个客户端在每个时刻的记录是一条这样的连接 | `OuterWorld.phist_o`、函数模型的契约；登记使用时客户端依次使用（`OuterSeen.hist_turn`） |
| `OuterSeen.asks_seen`、`OuterSeen.takes_seen`、`OuterSeen.vague_seen` | 请求与编号就是 nginx 的；使用归属只取自客户端的声明；归属未知的准确条件 | 同上 |
| `OuterSeenWit.never_strict`、`OuterSeenWit.seen_beside` | 发送不可能合法，响应方向没有失步，也没有未定 | 具体执行 |
| `OuterWit.three_states`、`OuterWit.misled_wrong` | 与严格客户端并存的三种状态；客户端自己造成的归属违反 | 接口实例，不是程序记录 |

## 后续上游连接、多次尝试与重试 DELTA-D2-B

见 [`delta-d2-b.md`](delta-d2-b.md)。nginx 代理与 nginx 源站的函数模型，单个源站地址，重试指令取默认值；客户端可以发送任意字节；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TryRule.default_again` | 再试一次，当且仅当用的是缓存连接、以 ERROR 失败，并且请求还没有开始发送或方法不是 `POST`、`LOCK`、`PATCH` | 源码判断的人工转写；默认配置、单个地址 |
| `TryRule.rule_sound`、`TryRule.rule_full`、`TryRule.retry_only` | 模型的重试步骤与这条转写出的规则双向对应，没有别的步骤能重试 | 函数模型；不是程序与模型的行为等价；更精确的一层见 D2-C2-A |
| `TryBook.one_end`、`TryBook.end_says` | 每次尝试正在进行，或恰好有一种结束方式；每种结束方式的状态事实以后一直成立 | 代理的任意执行 |
| `TryBook.tried_again`、`TryBook.all_but_last`、`TryBook.other_conn` | 后一次尝试只在前一次被放弃以后开始；各次在不同的连接上 | 同上 |
| `TryBook.next_after_whole`、`TryBook.given_up` | 同一连接的下一次尝试只在响应读完以后；被放弃的尝试在用过的连接上，`POST` 等方法没有写出任何字节 | 同上 |
| `TryFacts.attempt_lines`、`TryFacts.read_arrived` | 到达的是写出的前缀，写出的是请求的前缀；源站读完的请求已写完并到达 | 任意客户端的联合执行；后一项另需 `Sendable` |
| `TryFacts.lost_still` | 尝试以读完响应以外的方式结束以后，代理一侧的连接状态永远不变 | 联合执行 |
| `TryFacts.once_read_once` | `POST`、`LOCK`、`PATCH` 的请求至多有一次尝试被源站读完 | `Sendable` |
| `TryFacts.source_attempt`、`TryFacts.given_up_no_source`、`TryFacts.ended_source` | 响应取自没有被放弃的那次尝试；其他各次都已放弃，不是任何响应的来源 | 函数模型的契约 |
| `TryTwo.retry_beside` | `HEAD` 写完后连接失败并重试，两次都被源站读完；`POST` 未写出时失败并重试；与分块正文、413 拒绝在同一个执行中。长期回归实例 | 模型的具体执行 |

## 源站处理与请求生命周期 DELTA-D2-C1

见 [`delta-d2-c1.md`](delta-d2-c1.md)。nginx 代理与 nginx 源站的函数模型；客户端可以发送任意字节；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxServe.never_processed`、`NgxServe.only_bad` | 处理程序得不到正文的任何字节；正文中途被拒绝只因分块格式错误 | `return 200` 或静态文件配置；规则是源码的人工转写 |
| `NgxServe.answer_when`、`NgxServe.returns_files` | 处理程序只在四种情形回答；`return 200` 的执行都是静态文件配置的执行 | 同上 |
| `NgxServe.apart`、`NgxServe.reading_up`、`NgxServe.over_still`、`NgxServe.whole_is` | 回答不改变读取位置；读取位置只增不减，放弃以后不变；读完与 `OriginRequestCompleted` 相同 | 源站的任意步骤 |
| `NgxServe.next_needs_whole`、`NgxServe.answer_known`、`NgxServe.answer_once` | 读后一个请求之前，前一个已读完；处理程序回答的请求头部已读完；一个请求至多一个最终响应 | 源站的任意执行 |
| `ServeJoint.may_wait`、`ServeJoint.may_hang`、`ServeJoint.goes_on_alone` | 源站可以停在任何位置，以后恢复或不恢复；代理放弃尝试以后也如此 | 任意客户端的联合执行 |
| `ServeJoint.handled`、`ServeJoint.refused` | 处理程序手上的请求、被拒绝的请求，是同一连接同一编号的尝试，并已开始到达 | `Sendable` |
| `ServeJoint.made_once`、`ServeJoint.made_for`、`ServeJoint.never_before` | 每个响应恰由一步产生，产生时它所回答的请求已开始写出并开始到达 | 后两项另需 `Sendable` |
| `ServeJoint.late_unused`、`ServeJoint.later_waits` | 已放弃的尝试得到的响应，没有登记为任何客户端响应的转发来源；源站不越过没有读完的请求 | 联合执行 |
| `ServeTwo.serve_beside`、`ServeTwo.may_end` | 正文没有到齐就回答，连接被另一个客户端复用并失败，源站此后读完两个请求并迟到地回答；也可以直接关闭，永远读不完 | 模型的具体执行，`return 200` 配置 |

## 上游响应的事务对应 DELTA-O73-A

见 [`delta-o73-a.md`](delta-o73-a.md)。`OuterWorld.phist_o` 的每个执行与每个有限前缀；nginx 代理与 nginx 源站的函数模型；客户端可以发送任意字节；机制前提 `PoolView.Alone`。前提统一为函数合同、上游名字合法与 `Sendable`（由 `Of_sent … Small_chunks` 得到）。只说位置与归属，没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `UpTurn.turn_all`、`UpOuter.responses_same` | 代理在一条连接上读到的第 `i` 个响应，就是源站为第 `i` 次尝试产生的第 `i` 个响应；起点相同，读完时终点相同，没读完时不越过终点 | `Sendable` |
| `UpOuter.transaction`、`UpOuter.octet_from` | 客户端的一个转发响应、其中的一个字节，恰好对应一个源站响应、一次尝试与一个客户端请求 | `Sendable` |
| `UpOuter.responses_apart`、`UpOuter.outer_agree` | 一份源站响应的字节不会出现在两个客户端或两个请求的响应中；`SKPool.UpAgree` 成立 | `Sendable` |
| `UpOuter.idle_even`、`UpOuter.failed_never` | 空闲的开放连接上没有遗留的响应字节；被放弃或失败的尝试得到的响应，以后任何时刻都不会被使用 | `Sendable` |
| `UpOuter.old_filled` | `PoolApart.pool_apart` 所说的取用都是这里所说的取用；只有这一个方向 | `PoolWorld.phist_w` |
| `UpOuter.late_unread` | 提前响应、放弃后重试与没有被读取的迟到响应在同一个执行中 | 模型的具体执行 |

## nginx 静态文件源站 DELTA-O84

见 [`delta-o84.md`](delta-o84.md)。nginx 1.31.10 与自带的 `conf/nginx.conf`，源站单独的函数模型，规则是源码的人工转写。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxFile.reply_len`、`NgxFile.parts_ok`、`NgxFile.single_exact` | 头部的长度等于计划发送的总长度；每个区间不空且在文件内；单段 206 的内容就是 `Content-Range` 指明的字节 | 文件长度非负；多段的边界为 20 个字节；`single_exact` 中文件内容不变 |
| `NgxFile.reply_codes`、`NgxFile.range_codes`、`NgxFile.cond_codes`、`NgxFile.error_code` | 可能的状态码，以及各自需要什么条件 | 文件长度非负 |
| `NgxFile.sent_right`、`NgxFile.still_file`、`NgxFile.short_is_less` | 发出的字节来自文件在某个时刻的同一位置；文件变短时停止，比声明的少 | 第二项：文件没有改变 |
| `NgxFileRfc.verdicts`、`NgxFileRfc.all_four` | 条件判断与 `Conditional.eval_pre` 相同，当且仅当四种情形都不出现；四种都有实例 | `GET` 或 `HEAD`；`NgxFileRfc.Reads`；修改时间不早于 1970 年 |
| `NgxFileRfc.asked_single`、`NgxFileRfc.head_range`、`NgxFileRfc.backward` | 起点在文件内的单段范围与参考语义相同；`HEAD` 也使用 `Range`；倒置的范围得 416 | 第一项：没有 `If-Range`，各数小于 $2^{63}$ |
| `NgxFileRun.file_steps`、`NgxFileRun.file_client`、`NgxFileRun.plain_old`、`NgxFileRun.file_discards` | 与 D2-C1 执行规则的关系；正文不交给处理程序 | 源站的任意执行 |
| `NgxFileRun.file_text`、`NgxFileRun.claimed` | 连接上的字节是各响应文本的前一部分；头部的长度等于计划的总长度 | 已建模的执行 |
| `NgxFileRun.last_still`、`NgxFileRun.last_request`、`NgxFileRun.mute_short` | 412 或写出失败以后，不再有新的请求；写出失败以后响应永远不完整 | 同上 |
| `NgxFileTwo.ends_412`、`NgxFileTwo.gives_206`、`NgxFileTwo.cut_short`、`NgxFileTwo.page_405` | 412 后关闭、单段 206、发送中断、正文格式错误而状态为 405 | 模型的具体执行 |

## 静态文件源站的独立角色接口 DELTA-O94-A

见 [`delta-o94-a.md`](delta-o94-a.md)。接口与实现无关；角色是 nginx 1.31.10 与自带的 `conf/nginx.conf` 的函数模型。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Service.host_hist`、`Service.hosted_runs` | 系统的每个执行在源站一侧都是源站自己的执行，每条连接上读取不超过送到 | `Service.Hosted`；第二项另需 `Fit_origin` |
| `Service.family`、`Service.still_can` | 任意若干条连接上的执行可以同时出现；一条连接上能走的一步不因别的连接而失去 | 第一项：`Service.Fed`，初始状态唯一；第二项：`Fit_origin` |
| `Service.joint_hosts`、`NgxFileRole.beside_any`、`ServeHost.any_hosts` | 单连接组合（任意代理）与已有的多客户端联合执行都满足接口 | 后者的源站是 `NgxChunk.nginx_body` |
| `NgxFileRole.role_file`、`NgxFileRole.role_all`、`NgxFileRole.no_page_old` | 与 O84、D2-C1 的执行规则的关系 | 第二项：`NgxFileRole.Tied`；第三项：没有先选定的错误页 |
| `NgxFileRole.record_right`、`NgxFileRole.made_why`、`NgxFileRole.one_answer` | 来由为 `ByReply`、`ByBody`、`ByPage` 的响应对应编号相同的请求；一个请求最多一个最终响应 | 角色的任意执行 |
| `NgxFileRole.reads_up`、`NgxFileRole.answers_apart`、`NgxFileRole.wire_front` | 读取位置只增不减，最终响应不改变它；响应文本在字节中的位置 | 同上 |
| `NgxFileRole.hosted_tells`、`NgxFileRole.done_stays`、`NgxFileRole.silent_stays` | 事实一直成立；`Done` 以后没有新的响应；`Silent` 以后不再写出 | 满足接口的任意系统 |
| `NgxFileRoleTwo.three_at_once`、`NgxFileRoleTwo.page_made` | 三条连接同时得到 412、206 与中断的 200；先选定错误页的 405 | 模型的具体执行 |

## HAProxy 的独立角色与共享连接池 DELTA-D3-A

见 [`delta-d3-a.md`](delta-d3-a.md)。执行模型 `HapPool.mrun`；HAProxy 3.5.0 默认配置的函数模型；客户端与源站可以写出任意字节。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapPoolLine.line_all` | 一条上游连接上出现下一个请求时，上一个请求已写完，最终响应已读完 | 任意执行；“读完”按 HAProxy 的解析 |
| `HapPoolLine.pool_all` | 池中的连接没有请求在使用，到达的字节都已读过，并且只在一处 | 任意执行 |
| `HapPoolLine.first_new`、`HapPoolLine.bound_to` | 第一个请求总是得到新连接；专用连接只有一个客户端使用 | 同上；`http-reuse safe` |
| `HapPoolFacts.pool_paired`、`HapPoolFacts.m_paired`、`HapPoolFacts.one_maker` | 取自上游的响应，取自 HAProxy 认为在回答这个客户端这个请求的消息；一条上游消息只由一个请求生成 | 同上；HAProxy 自己的配对 |
| `HapPoolFacts.m_grows`、`HapPoolFacts.port_adds`、`HapPoolFacts.port_fit` | 事实一直成立；各端口只增加字节，满足组合接口对“送到”的要求 | 第一项：任意执行 |
| `HapPoolTwo.alone_run` | 只与对方往来的客户端与连接，其执行就是单连接模型的执行 | `HapPoolTwo.alone` |
| `HapPoolTwo.two_clients` | 客户端 1 的第二个请求使用客户端 0 用过的连接 | 模型的具体执行 |

## HAProxy 与 nginx 静态文件源站的联合执行 DELTA-D3-B

见 [`delta-d3-b.md`](delta-d3-b.md)。执行模型 `HapFileWorld.jhist`；HAProxy 3.5.0 默认配置与 nginx 1.31.10 静态文件源站的函数模型；客户端可以写出任意字节；限于已建模的执行（DELTA-O96、O97）。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFileWorld.joint_hap`、`HapFileWorld.joint_srv`、`HapFileWorld.joint_hosts` | 从每一边看，都是那一边单独的一个执行；满足源站角色的接口 | 任意执行，任意不短于一秒的 `keepalive_timeout` |
| `HapFileFacts.read_owned`、`HapFileFacts.owner_kept` | 源站读到的每个字节属于唯一一个客户端的唯一一个请求，以后不变 | 同上；次数上限非零；请求编号取自 HAProxy 对客户端输入的解析记录 |
| `HapFileFacts.made_traced` | 源站每个响应所回答的请求，由第一个字节对回唯一一个客户端请求 | 同上；不含 `100 Continue` 与读取头部时就作出的拒绝；nginx 复用连接的函数合同 |
| `HapFileFacts.same_number` | 源站读完的第 `n` 个请求就是 HAProxy 的第 `n` 条消息 | `ReqAgree.Contracts`；`HapFileFacts.Texts` |
| `HapFileFacts.delivered` | HAProxy 写给客户端的最终响应，是源站为它的这个请求生成的 | `ReqAgree.Contracts`；`HapFileFacts.Texts`；`HapFileFacts.PairsAsMade`，没有证明；响应有上游来源 |
| `HapFileFacts.ended_told`、`HapFileFacts.ended_why`、`HapFileFacts.idle_end` | 因对端关闭而离开连接池时，nginx 的结束已到达；来自空闲计时器时，至少已过 `keepalive_timeout` | 任意执行 |
| `NgxServerFacts.line_fits`、`NgxServerFacts.keep_closes`、`NgxServerFacts.count_cap`、`NgxServerFacts.old_one_more`、`NgxServerFacts.throws_end`、`NgxServerFacts.quit_none` | 源站的传输、计时器、次数、年龄、延迟关闭与 worker 退出 | 任意对端 |
| `HapFileTwo.shared_then_closed` | 两个客户端先后使用连接 0，双方记录一致，65 秒后由 nginx 关闭并离开连接池 | 模型的具体执行；65 秒，其余为默认值 |

## HAProxy 边收边发的响应 DELTA-O97

见 [`delta-o97.md`](delta-o97.md)。执行模型 `HapFlow.fhist` 与 `HapFlowWorld.ohist`；HAProxy 3.5.0 默认配置的函数模型；上游可以发送任意字节；不含分块响应（DELTA-O102）。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFlow.pool_under`、`HapFlow.pool_in` | 去掉正在读取与写出的部分，就是连接池模型的执行；连接池模型的每个执行也在其中 | 任意执行 |
| `HapFlowSays.in_order`、`HapFlowSays.read_in_order` | 写出的正文不超过已读的，已读的不超过已到达的 | 任意执行 |
| `HapFlowSays.last_can`、`HapFlowSays.end_can` | 正文读满以后可以结束读取，写满以后可以结束写出 | 有长度的响应；仍由处理它的流占用 |
| `HapFlowSays.every_octet`、`HapFlowSays.given_from`、`HapFlowSays.told_from` | HAProxy 写给客户端的响应字节或者在 HAProxy 生成的头部中，或者等于上游连接上一个确定位置的字节 | 任意执行；来自上游的最终响应，其他消息只归到写出记录 |
| `HapFlowSays.out_grows`、`HapFlowSays.cut_down`、`HapFlowSays.cut_up` | 已写出的字节不变；客户端一侧结束以后不再写出；放弃上游连接以后不再读取，已读的仍可以写出 | 任意执行 |
| `HapFlowSays.not_kept`、`HapFlowSays.back_whole` | 正在读取或中途放弃的连接不在连接池中；只有读完最后一个响应才变为空闲 | 任意执行 |
| `HapFlowTwo.part_then_whole`、`HapFlowTwo.until_close` | 部分转发以后完成，或者中途断开；以连接关闭定界的响应 | 模型的具体执行 |
| `HapFlowWorld.under_hist`、`HapFlowWorld.joint_in` | 与 DELTA-D3-B 的联合执行双向兼容 | 任意执行 |
| `HapFlowWorld.four_places`、`HapFlowWorld.given_made`、`HapFlowWorld.whole_made` | 写出、读取、到达、nginx 写出依次不减；正文每个字节属于 nginx 的某个响应 | 任意执行；最终响应 |
| `HapFlowServe.sent_on` | nginx 的文件先部分转发，再完整转发，连接进入连接池 | 模型的具体执行；65 秒，其余为默认值 |

## 传输、重试与关闭 DELTA-D2-C2-A

见 [`delta-d2-c2-a.md`](delta-d2-c2-a.md)。执行模型 `TcpWorld.lhist`；nginx 代理与 nginx 源站的函数模型；客户端可以发送任意字节；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TcpWorld.lay_under`、`TcpLift.lift` | 每个执行都是任意客户端联合执行的一个执行；反方向对一类执行成立 | 反方向：最后状态没有察觉过结束 |
| `TcpWorld.fit_all`、`TcpFacts.lines`、`TcpFacts.waits_there` | 读取 ≤ 到达 ≤ 写出；到达的结束确实发生过；已到达的字节一直可读 | 任意执行 |
| `TcpLine.one_end_moves`、`TcpFacts.end_is_local`、`TcpFacts.line_silent` | 没有一步同时改变连接两端的程序；一端的关闭不改变另一端；到达与路径失败不改变任何程序 | 同上 |
| `TcpFacts.comes_later`、`TcpFacts.found_later` | 关闭、关闭到达、nginx 察觉，是严格先后的三个时刻 | 同上 |
| `TcpFacts.other_then_pool`、`TcpFacts.pool_then_other` | 客户端或源站的一步与代理的一步可以交换，记录相同 | 两步在同一状态下都能走 |
| `TcpFail.again_iff`、`TcpFail.next_rule`、`TcpFail.retry_gate` | 重试的充要条件，共四项：缓存连接、原因是连接的结束、没有察觉客户端离开、没有调用写出或方法不受限制；旧模型的重试中恰好留下符合条件的 | 源码判断的人工转写；默认配置、单个地址 |
| `TcpFail.log_book`、`TcpFail.log_true`、`TcpFail.fail_note` | 每次尝试的结束都有记录，写下时模型对那种原因规定的条件成立；失败的都记有一种原因 | 任意执行；不说明具体程序原因已精确恢复 |
| `TcpFail.again_note`、`TcpFail.own_note`、`TcpFail.timed_note`、`TcpFail.eof_note` | 重试只因连接的结束；超时不引起重试；读到关闭为止的响应，源站确已结束发送并且内容已全部读取 | 同上 |
| `TcpTwo.two_rules` | 程序状态相同、传输或观察不同的状态，重试的裁决不同 | 模型的具体执行 |
| `TcpTwo.half_closed` | 客户端半关闭，nginx 放弃而不回答，源站仍读完请求并回答 | 同上 |
| `TcpTwo.timer_race` | 响应已到达而没有读取时，读取与读取计时器触发都可以是下一步 | 同上；没有时钟 |

## 旧实例与新传输模型的对应 DELTA-O91

见 [`delta-o91.md`](delta-o91.md)。执行模型与范围同上。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TcpWhen.lift_at` | 旧执行在新的一层中存在，每个时刻的程序状态与次序相同，请求字节按给定的时刻表到达 | 最后状态没有察觉过结束；时刻表不少于已读取、不多于已写出、不减少 |
| `TcpWhen.at_once`、`TcpWhen.as_read` | 写出即到达、读取时才到达，都是合法的时刻表 | 任意旧执行 |
| `TcpWhen.must_cut` | 因连接的结束而失败的尝试，若源站至今没有结束发送，原因就是路径失败 | 新的一层中的任意执行 |
| `TcpOld.retry_there`、`TcpOld.serve_there` | D2-B 与 D2-C1 的实例在新的一层中存在，附关键时刻的写出、读取与失败原因 | 模型的具体执行；没有时钟；`LifeOld.timeless` 给出带时钟的对应 |

## 异常生命周期与计时器 DELTA-D2-C2-B、DELTA-O90

见 [`delta-d2-c2-b.md`](delta-d2-c2-b.md)。执行模型 `LifeWorld.thist`；nginx 代理与 nginx 源站的函数模型，各有任意多个 worker；客户端可以发送任意字节；机制前提 `PoolView.Alone`。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LifeWorld.life_under`、`LifeOld.timeless`、`LifeOld.timeless_same` | 每个执行都是传输层的一个执行；反过来，传输层每个执行的程序状态与步骤都保留 | 反方向：时间停在 0，超时记录改写；没有超时记录时原样进入；不说明原始超时与时间次序可达 |
| `LifeTime.never_early`、`LifeTime.set_before`、`LifeTime.timed_by`、`LifeTime.reply_waits` | 处理计时器时期限已过；刷新过的计时器最多早 300 毫秒；每条超时记录都来自一个已过期限的计时器 | 任意执行；默认值 |
| `LifeTime.in_order`、`LifeTime.blocks_clock` | 同一个 worker 按期限次序处理，处理完以前不再读取时钟 | 源码机制的人工转写 |
| `LifeTime.other_first`、`LifeTime.others_keep`、`LifeTime.idle_margin` | 不同 worker 之间没有次序，互不改变计时器；源站先关闭空闲连接，要求代理的时钟落后约 `keepalive_timeout` − 60 秒：75 秒时为 15 秒（`LifeTime.idle_margin_75`），65 秒时为 5 秒（`LifeTime.idle_margin_65`） | 任意执行；上游空闲 60 秒 |
| `LifePart.ladder`、`LifePart.end_fixed`、`LifePart.told_fixed` | 读取 ≤ 到达 ≤ 写出 ≤ 生成；结束发送以后写出的长度不变 | 任意执行 |
| `LifePart.cut_marks`、`LifePart.one_hop` | 截断把响应标为不完整，不写出字节；两段连接的结束是两步 | 同上 |
| `LifeEnd.life_silent`、`LifeEnd.worker_apart` | 进程与时钟的步骤不改变程序、连接与到达的内容；不同 worker 的客户端不共用上游连接 | 同上 |
| `LifeEnd.quit_connects`、`LifeEnd.quit_never_again`、`LifeEnd.quit_says`、`LifeEnd.quit_closes`、`LifeEnd.exit_clean` | 退出中的 worker 以后的尝试总是新建上游连接，写明关闭，不保持连接；没有占用上游连接的请求此后不重试；自行退出时没有连接在等待 | 退出规则的人工转写；`quit_never_again` 要求那时没有占用上游连接 |
| `LifeEnd.dead_still` | 被结束的 worker 不再读、写或回答 | 任意执行 |
| `LifeEnd.fault_own`、`LifeEnd.fault_not_again`、`LifeEnd.fault_any` | 分配失败等 nginx 自己的问题可以随时发生，只引起自己回答或截断，不引起重试 | 同上 |
| `LifeEnd.release`、`LifeEnd.close_idle`、`LifeEnd.close_up`、`LifeEnd.no_leak` | 任何状态下都存在释放占用的连接而不写出字节的执行；没有请求使用的上游连接总有计时器 | worker 启动过；存在性结论，没有活性保证；`no_leak` 要求它存活 |
| `LifeTwo.late_answer` | 期限已过而响应刚到达时，回答 504 与读取响应都可以是下一步 | 模型的具体执行；带时钟 |
| `LifeTwo.part_answer` | 源站写出一部分响应后被结束，nginx 重试，源站已处理过请求 | 同上 |
| `LifeTwo.reload_beside`、`LifeTwo.killed_beside` | 重载时旧 worker 完成已有请求；worker 被结束时客户端什么也没有收到，而源站已写出整个响应 | 同上 |

## 其余旧实例在最新模型中的核对 DELTA-O92

见 [`delta-o92.md`](delta-o92.md)。执行模型 `CacheWorld.qhist`，默认时长与上限，范围同 DELTA-O95。没有无失步的结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `OldOne.one_kept` | 旧执行在最新模型中存在，每个时刻的程序状态与次序相同，允许 nginx 处于延迟关闭 | 至多建立过一条上游连接，并且它没有在空闲时关闭（最后仍打开，或使用它的响应已决定用完就关闭）；最后状态中客户端没有察觉过结束，nginx 没有发现客户端离开；以连接结束为界的正文都完整读完；次数在默认上限之内；全部在时刻 0 |
| `OldOne.one_enters` | 传输层中的执行进入最新模型，并且可以继续加步骤 | 至多一条上游连接，它没有在空闲时关闭；次数在上限之内；任意上限，缓存至少 1 条，延迟关闭的总时间至少 5 秒 |
| `OldTwo.two_clients_kept`、`OldTwo.beside_a_refusal_kept`、`OldTwo.refused_by_origin_kept`、`OldTwo.chunks_beside_kept`、`OldTwo.outside_beside_kept`、`OldTwo.meant_else_kept`、`OldTwo.hundred_beside_kept`、`OldTwo.loose_through_kept` | 同名的旧实例，陈述不变，并且在最新模型中 | 模型的具体执行；没有步骤之间的时长 |
| `OldTwo.refused_closed_kept` | 源站拒绝以后，nginx 先关闭，源站得知以后才关闭；归属与旧实例相同 | 模型的具体执行 |
| `OldEnd.end_by_timer` | 请求已回答而最后一个字节没有到达，5 秒以后源站因计时器关闭，请求永远不会读完 | 模型的具体执行；默认值 |
| `OldEnd.keep_gap`、`OldEnd.not_by_keep` | 客户端连接因 `keepalive_timeout` 关闭时，同一 worker 仍空闲的上游连接至少晚 `keepalive_timeout` − 60 秒开始空闲：75 秒时为 15 秒（`OldEnd.keep_gap_75`），65 秒时为 5 秒（`OldEnd.keep_gap_65`） | 任意执行；上游空闲 60 秒；第二项要求 `keepalive_timeout` 长于 60 秒 |
