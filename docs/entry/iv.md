<!-- 具体实现验证 IV：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-proved 1290 -->
- IV-I：nginx 实现侧模型 `IStep` 与 HAProxy 实现侧模型 `IStepH` 的组合，在 PC 的域 `Env ∧ IGave` 上，nginx 一侧以五个局部接口为前提（`IVNgxHapStage.nh_stage_i`）。原来的 PES 读法（IV01–IV10）已退役，见 [`history.md`](history.md)。结论在实现侧模型上，不是关于 C 程序的结论。

<!-- entry results-proved 1300 -->
- IV11–IV20（IV-II-A）：nginx 1.31.10 的连接保持决策有了程序语义的证明。`ngx_http_handler`（逐字切取，结构体与位域完整）在 Clight 语义下的每次执行，运行到 `ngx_http_core_run_phases` 时 `r->keepalive` 恰好是 `SpecKeepalive.handler_keepalive` 的值（`KaRun.ka_run_model`、`KaWit.ka_run_exact`）。所以 nginx 局部合同中的关闭合同（N8k）是定理，不再是前提（`KeepLink.close_contract`）。字段在调用方之间的传递有两个函数仍靠人工审查；局部决策之后的提前关闭属于环境。

<!-- entry results-proved 1310 -->
- IV21–IV30（IV-II-B1）：nginx 的头部处理合同（N8i）不再是一整条前提。处理被写成逐行的程序关系：查一次处理函数表，至多调用一次处理函数。不可重复的头部、Connection 与普通头部三个处理函数的结果从 VST 合同读出；查表与静态表一致、字段为 NULL 当且仅当名字没有出现过、沿列表的组合都是定理（`IVNgxHand.hand_contract`、`HandLink.hand_contract_c`）。运行时散列表的建立、处理循环与状态表示是单独登记的人工审查；Host、User-Agent、Proxy-Connection 三个处理函数由 IV-II-B3、IV-II-B4 证明。

<!-- entry results-proved 1320 -->
- IV31–IV40（IV-II-B2）：nginx 的 request-target 合同（N8j）不再是前提。请求行解析函数按 VST 合同留在请求结构体中的指针，标出的字节区间就是完整的原始 target，与参考读者的 `t_target` 相同（`IVNgxTarget.target_contract`、`TargetLink.c_target_of`）。origin、absolute、authority 三种形式分别处理；absolute-form 的 URI 严格短于 target，所以没有用 URI 的定理代替。指针在解析之后不变、多次读取时两份合同的拼接仍是人工审查。

<!-- entry results-proved 1330 -->
- IV41–IV50（IV-II-B3）：nginx 的 Host 合同（N8d）不再是前提。请求行的检查从调用方合同的事件读出，被检查的字节恰好是解析函数两个指针标出的区间（`HostLink.host_line_of`）。`ngx_http_process_host` 整个函数有了 VST 证明，六种结局分开陈述，头部处理剩余的前提从三个处理函数减为两个（`SemHost.host_call`）。被接受的请求中两处 Host 都合法，请求行的 Host 决定服务器名；两处不同不会被拒绝（`IVNgxHost.two_hosts`）。内存分配与虚拟服务器选择是登记的环境前提。`process_request_header` 的合同由 IV-II-B4 处理。

<!-- entry results-proved 1340 -->
- IV51–IV60（IV-II-B4）：nginx 的五个局部合同全部从程序一侧实例化。`process_request_header` 的结果从 VST 合同的后置条件读出，真实调用与模型输入之间的差别由 `SpecPrhCall.Rep` 写明并证明不影响决策；User-Agent 与 Proxy-Connection 处理函数有了函数体证明。`PrhLink.local_contracts_all` 唯一的前提是散列表的内容，连接级证据与 Profile 结论不再含有关于局部决策的任意前提。环境失败时不作结论，并证明了这些条件不能省略。`headers_in.server` 与 `port` 的状态对应还没有证明（N8d5）。

<!-- entry results-proved 1350 -->
- IV61–IV70（IV-II-C1）：五个局部关系在同一份请求状态上组合。一个请求依次经过请求行、Host 检查、头部处理、头部整理与关闭判定，每个阶段从上一个阶段留下的状态出发；每条这样的运行，包括拒绝的运行，结局都等于参考决策（`StateLink.joint_refines_c`）。解析器接受的每一行都有这样的运行（`StateLink.joint_exists_c`），这是单独的定理。六个头部处理函数对共享内存的作用由 VST 合同推出，没有写到的字段由框架规则保持不变，N8i6 不再是人工审查。连接模型只依赖头部整理结果的三个分量（`IVNgxObsConn.run_obs`）。调用者的调用顺序，以及两次调用之间不写这些字段，仍靠读源码。

<!-- entry results-proved 1360 -->
- IV71–IV80（IV-II-C2-A）：nginx 有了一份不依赖任何候选理论的实现语义。15 个文件只依赖 `model/` 与 VST 单元，在加载路径上没有参考解析器、连接模型、Profile v3、SD 与 PES 的环境里独立编译和审计。单次调用满足合同时，一个请求的联合运行恰好是函数 `sem_fun` 的值（`IVNgxSemRun.run_is_fun`）；被接受请求的 target、URI、头部字段、正文决策与关闭决策都是请求行与头部行的函数（`IVNgxSemObs.obs_state`）。`allow_connect` 是配置参数，服务器名长度的自由度是显式参数并登记为义务（N8t2）。旧候选是这份语义的使用者：默认配置下，流短于最大 chunk 长度时，`WRun` 的结局 `RsAcc`（不含 HTTP/0.9）就是连接模型的决策（`IVNgxState.wire_idec`）。一条连接上的多个请求不在其中。

<!-- entry results-proved 1370 -->
- IV81–IV90（IV-II-C2-B）：nginx 处理一个请求的调用者写成了逐步转换的机器 `CStep`，每一步只是一次读取、一次解析器调用、一次缓冲区变化或一次函数调用，不引用 `JRun` 与 `WRun`。它的每次完整运行都对应一次从字节流开始的运行，结局与程序状态一致（`IVNgxCallerRun.caller_refines`）。不论请求行分几次读取、缓冲区是否移动，请求的指针仍指向流中同样的字节；头部整理、正文与关闭判定读取的都是流与头部行的函数。请求行与头部循环的 VST 合同的每次运行，都是这个调用者的运行（`SemCaller.line_steps`、`SemCaller.head_steps`），所以这两个循环的出口与调用顺序不再靠阅读源码（N8o1–N8o4）。

<!-- entry results-proved 1380 -->
- IV-F20–IV-F27（IV-II-FINAL）：nginx 的阶段性闭合。调用者没有结局的结束必须带原因，请求行与头部循环中只能发生在解析器还没有回答时，或在一行将要保存时；合同中正常完成与协议拒绝的请求不会被记成这样的结束（`IVNgxCallerRun.cut_line_waits`、`SemCaller.line_sure`、`SemCaller.head_sure`）。头部循环的调用顺序只由循环合同推出（`SemCaller.loop_order`），对处理函数的假设缩小为 `Handled`。从两个循环的合同到字节流运行 `WRun` 合成一条定理（`SemCaller.contracts_refine`）。

<!-- entry results-proved 1390 -->
- IV-F28、IV91–IV100（IV-III-A）：HAProxy 的独立实现语义。chunk size 行与 Content-Length 等四个 C 函数的 VST 证明改以 HAProxy 自己的函数陈述，编译时不再加载 fv-http；原生请求状态 `HapState.hapreq` 与阶段调用；对任何满足 `StagesOk` 的头部与 trailer 阶段，字节记账（`HapObs.hrun_account`）、结束的请求的正文（`HapObs.hrun_done`）与结果同分段方式无关（`HapObs.hrun_result`）。与手写模型的一致是单独的适配定理（`IVHapCand.run_hap_req`）。

<!-- entry results-proved 1400 -->
- IV101–IV150（IV-III-B1 至 IV-III-FINAL）：HAProxy 的阶段性闭合。头部解析函数与正文函数的 C 证明接到独立的实现语义；头部分多次到达、就地改写与重新解析都在语义之内（`MachInc.mach_inc_ok`、`MachBuf.head_return`、`Verif_data.body_parse_msg_data`）。调用者 `h1_process_demux` 写成自己状态上的逐步转换，它的每次有限运行都与一个请求结果一致（`HapDemuxSem.demux_sem`）。完成的请求从一个与输入等长、只在已读部分可能被改写的缓冲区读出（`HapFinal.reports_buffer`）；没有改写时就从输入本身读出，并且与到达方式无关（`HapFinal.quiet_exact`、`HapFinal.quiet_same`）。这是带显式可信前提的精化证明：C 的循环就是这个调用者仍靠阅读（H8k4）。

<!-- entry results-proved 1410 -->
- IV151–IV160（IV-IV）：nginx 与 HAProxy 两份实现语义的接口审计。两者可以在同一个文件中引用，不加载参考解析器、Profile 或 SD，并由检查脚本保证（`IVBoth.ngx_leaves`、`IVBoth.hap_leaves`、`IVBoth.hap_settled`）。直接可比的是被接受的请求与剩余字节；结束方式、改写与分段无关性的条件不同，逐项列出。没有设计统一的抽象，也没有比较两者的接受集合。

<!-- entry results-proved 1420 -->
- IV161–IV170（IV-V-A）：两个实现接受的请求都严格消费输入（`IVConsume.ngx_consumes`、`IVConsume.hap_consumes`，后者含改写与撤销）。nginx 接受的带头部的请求与字节的到达方式无关：同一条流的两次接受，观察、正文与剩余字节都相同（`IVSettled.ngx_settled`）；对每个固定的配置成立，前提是单次调用的合同，函数模型上只剩处理函数表的条件（`IVSettled.ngx_settled_models`）。不涉及拒绝的结果，也不保证每个输入都有结果。

<!-- entry results-proved 1430 -->
- IV171–IV180（IV-V-B）：nginx 请求写方的独立语义，只到分段。`ngx_http_proxy_create_request` 返回成功时，`u->request_bufs` 处的缓冲区链就是组装好的请求（`Verif_pcr_writer.body_pcr_writer`）；如果发送过程满足写明的前提 MI3-P1，一条上游连接上的字节就是各个请求首尾相接，最后至多一个没有写完（`SpecUpstream.w1`、`SpecUpstream.w1_bounds`）。组装、发送尝试与实际写出分开陈述。

<!-- entry results-proved 1435 -->
- IV181–IV190（IV-VI-A）：nginx 与 HTTP 形式语义之间第一条消息符合性定理。同一串字节，HF 从中读出请求、nginx 也接受时，nginx 保存的方法、target、版本、正文与保留的字段与 HF 的一致（字段值先去掉两端空白），并停在 HF 规定的下一个消息的起点（`NgxHF.request_same`、`NgxHF.message_same`）；HTTP/1.1 的 GET 与 POST 子域内两者是同一个 HF 请求（`NgxHF.first_same`）。前提是单次调用的合同，有具体见证（`NgxHFWitness.get_witness`、`NgxHFWitness.post_witness`）。HAProxy 有条件定理（`HapHF.hap_same`），头部解析与参考模型一致仍是前提。不涉及“nginx 接受的 HF 都读得出”，该方向有反例（`NgxHFWitness.accepts_more`），它是两者的覆盖差异，不等于不符合协议。

<!-- entry results-proved 1436 -->
- IV191–IV200（IV-VI-B）：一个请求在两份实现语义中的生命周期。nginx 接受时，已收到的字节恰好是头部段、正文与后续字节依次相接（`NgxLife.accept_parts`）；HAProxy 收到的字节或已被请求的某个阶段用掉，或原样留着，改写的范围由等待与撤销的历史给出（`HapLife.owned_history`、`HapLife.past_content`）。解析完成、交给处理程序、读完与返回是不同的步骤，各有见证。以“请求读取完成”为提交时，连接上首个被接受的请求在 HS 中是一次提交，区间就是客户端写出的请求（`LifeHS.ngx_client`；`LifeHS.hap_client` 以头部读法为前提，见 IV-VII-A）；这不涉及应用的处理，也不推广到多个请求。放弃字节、响应与关闭在两份语义中都没有事件，无法观察；没有提交的字节不能当作被放弃

<!-- entry results-proved 1437 -->
- IV201–IV210（IV-VI-C）：同一连接上的两个请求，有条件。如果实现复用连接时，后一个状态是全新的请求加上前一个请求剩下的字节（`NgxReuse.Reuse`、`HapReuse.HReuse`，**没有对真实程序证明**），并且客户端按请求划分逻辑写入、两个请求都被接受，那么两个请求都保持客户端写出的内容与消费位置，两个解析完成事件分别对应两次不同的逻辑写入，`ProcOrigin` 成立且不是空真（`ConnHS.ngx_two`、`ConnHS.hap_two`）。有两个请求的具体运行。响应、次序与应用的处理没有陈述

<!-- entry results-proved 1438 -->
- IV211–IV220（IV-VI-D1）：nginx 的后续请求从缓冲区中间开始时，每一步都对应从开头开始的单请求运行，结束时显示的请求相同（`NgxEntry.entry_refines`、`NgxEntry.shows_same`）。此前这只有人工审查。复用条件因此去掉两项要求，两个请求的定理在较弱的条件下成立（`ConnHS.ngx_two_in`）。nginx 复用时到达这个状态**仍然没有证明**

<!-- entry results-proved 1439 -->
- IV221–IV230（IV-VI-D2）：nginx 新请求的初始化由 C 源码证明。`ngx_http_create_request`（从 1.31.10 逐字切出，结构体与位域完整）的每次返回，要么是 `NULL`，要么是一个头部字段、消息长度、传输编码、连接选项、`r->keepalive` 与解析状态都是初值的请求（`CreateRun.create_request_init`）。前提是全局环境（`InitRun.Unit`）、一个只谈区域与清零、不提字段的分配合同、连接与日志的区域条件（`CreateRun.Entry`），以及固定的配置与 ABI；有具体分配器与具体执行说明结论不是空真（`InitWit.init_run_exact`）。初始字段因此有了独立的 C 级依据；同一次执行返回的内存怎样成为解析入口的状态还没有证明，`ConnHS.ngx_two_init` 仍以 `IR_model` 与 `TwoInit` 为前提。剩余字节的交接见 IV-VI-D3；决定保持连接的路径**仍然没有证明**

<!-- entry results-proved 1440 -->
- IV231–IV240（IV-VI-D3）：nginx 跨请求的缓冲区交接由 C 源码证明。对完整函数 `ngx_http_set_keepalive`（从 1.31.10 逐字切出），如果调用时缓冲区还有没消费的字节，在外部函数满足指定内存保持合同的条件下，每次返回的调用要么经过 `ngx_http_close_connection`，要么 `ngx_http_process_request_line(rev)` 首先读到的就是这些字节，新请求的字段都是初值（`Handoff.keep_handoff`）。普通缓冲区与大缓冲区两条路径都覆盖，各有一次具体执行（`HandWit.hand_paths`）。三个外部函数只以“写哪些位置”的合同出现。两个请求的定理因此改为引用这个合同（`ConnHS.ngx_two_hand`）。第一个请求的剩余字节已在该缓冲区里由 IV-VI-D4 部分给出；连接选择复用、事件循环的交付仍是前提，IV-O204-1 **没有闭合**

<!-- entry results-proved 1441 -->
- IV241–IV250（IV-VI-D4）：从请求正文结束到保持连接，剩余字节的连续性由 C 源码证明，覆盖两类强度不同的路径。没有正文，或 `Content-Length` 正文已全部在缓冲区中并由 `ngx_http_discard_request_body` 跳过时，`ngx_http_set_keepalive` 看到的字节恰好是头部与正文之后的字节，消费位置由该函数的执行推出（`BodyEnd.body_handoff`）；正文读入独立缓冲区时，以正文读取器已正确给出剩余字节为前提，`ngx_http_copy_pipelined_header` 把多读的字节完整地接回，包括更换缓冲区的两条路径（`BodyEnd.copy_handoff`）。正文为 `abc` 的一次执行与三条复制路径的执行说明前提可以成立（`BodyWit.kept_run`、`BodyWit.copied_runs`）。两个请求的定理因此在这两类路径上不再以 `Left` 为前提（`ConnHS.ngx_two_body`），换成头部解析器或正文读取器出口与 C 内存的对应条件。分块正文的过滤器、正文结束到保持连接之间相关内存保持不变（`BodyEnd.Held`）仍是前提，IV-O204-1 **没有闭合**

<!-- entry results-proved 1442 -->
- IV251–IV260（IV-VI-D5）：nginx 的解析器出口与下一请求的解析入口接上了前三轮的 C 证明，限于普通缓冲区与已完整到达的定长正文。请求行循环的合同在任意缓冲区起点都给出调用者语义的运行与内存对应（`SemEntry.line_exit_at`），一直到头部的空行（`SemEntry.entry_to_exit`）；`ngx_http_set_keepalive` 返回后整个缓冲区不变（`NextBuf.keep_buffer`），因此下一请求的循环不变式在前一个请求结束处成立（`Verif_process_line_new.line_inv_next`）。两个请求的定理不再以 `NgxBody.InPlace` 为前提（`ConnHS.ngx_two_exit`）：正文之后的字节由推导得到，并且存在一条不再读取就完成正文的运行；没有证明所有运行都不再读取。空行到正文入口之间的 `ngx_http_process_request_header` 由 `NgxExit.prh_exit` 接上。有一个起点为 26、正文为 `abc` 的组合见证（`ExitWit.joined`）。两个 C 单元与调用者语义看到同一块内存、`content_length_n` 等于解析出的长度、`BodyEnd.Held` 与控制路径仍是前提，IV-O204-1 **没有闭合**

<!-- entry results-proved 1443 -->
- IV261–IV270（IV-VI-D6）：nginx 同一连接上两个请求的主定理（`NgxTwoHS.ngx_two_requests`）。对调用者语义中每一个给定的执行，如果它与 C 记录相符、被调函数满足合同，两个请求在 `Corresponds` 的观察范围内与客户端写出的相同，结束位置一致，HS 中的两次提交各自恰好覆盖一次写出。第一个请求可以从任意偏移开始，正文须已全部在缓冲区中；第二个请求可以继续读取。第一段运行在正文入口后没有再读入字节时，两段输入首尾相接，HS 从第一个请求连续走到第二个（`NgxTwoHS.ngx_two_requests_continuous`）。有两个完整请求都被接受的见证（`TwoWit.two_accepted`）。这**不是**关于任意 C 执行的定理：C 代码到调用者语义仍是分段的存在性结论，对应条件是前提。剩余的可信前提冻结为四份清单，IV-O204-1 **没有闭合**

<!-- entry results-proved 1444 -->
- IV271–IV280（IV-VI-E）：nginx 在一条连接上读取两个请求，对应到 HF 服务器的运行 `HFServerConn.SRun`（`NgxTwoHF.ngx_two_taken`）。对每个给定的连续双请求执行，如果第一个请求允许连接保持（`ReqPersists false q1`），HF 服务器有一条运行读入相同的字节，依次取走两个请求，每次剩余的字节与 nginx 相同；HF 状态由 nginx 状态、当前阶段与此前的消费记录算出，路径上每个状态都有对应。这个条件是充要的（`NgxTwoHF.ngx_two_taken_iff`）：先一行 `close`、后一行 `keep-alive` 时 nginx 模型接受两个请求，而 HF 的服务器一旦取走第一个就不能继续（`HFWit.dev_kept_open`）。这是实现模型与 HF 的差异，不能由此推出安全性质被违反。限于非代理、请求方向；响应、拒绝与关闭没有实现证据，IV-VI-D 冻结的可信前提仍然适用

<!-- entry results-proved 1445 -->
- IV281–IV290（IV-VI-F）：HS 的请求方向安全性质转移到 nginx 的双请求执行。观察由 nginx 的接受位置与客户端的文本构造，不含 HF 或 HS 的结论；它等于一条合法 HF 连接运行 `JRun` 的观察，因此没有链式走私。没有剩余输入时客户端运行由定理给出（`NgxTwoSafe.ngx_two_safe_drained`）；nginx 已读入后续字节时，要求客户端运行覆盖全部到达的字节（`NgxTwoSafe.ngx_two_safe`）。给定写方的文本划分时，不经过 HF 也能得到没有走私，且不需要 `ReqPersists`（`NgxTwoSafe.ngx_two_safe_direct`）；因此存在不符合 HF 持久连接义务、但在指定写方边界下满足这条性质的执行（`SafeWit.dev_safe`）。只涉及客户端与 nginx 之间的一跳，不涉及代理与后端；IV-VI-D 冻结的可信前提仍然适用

<!-- entry results-proved 1446 -->
- IV291–IV310（IV-VII-A、IV-VII-B）：HAProxy 在一条连接上读取任意多个请求（`HapMany.hap_conn`）。对每个给定的连接执行，收到的字节恰好是客户端依次写出的各个请求，再加上缓冲区剩余；每个请求保存的内容与客户端的对应，HS 有一条执行，各次提交依次是客户端的各次写出。此前的两个前提都已换成更小的合同：头部读法在上层定理中是接口前提 `HeadReads`，在标签机侧是定理，以字段值函数与解析后检查的合同为条件（`HeadMain.mach_reads`），CONNECT 除外，有反例（`HeadCon.connect_differs`）；复用条件 `HReuse` 由 `h1s_destroy`、`h1_recv`、`h1s_new` 的函数模型推出（`HapReuse.reuse_derived`）。请求完成即已完整收到（`LifeHS.hap_whole`）。在模型中，HAProxy 只有在请求已读完时才继续读取；请求与各个响应也都允许保持连接，这一部分以连接模式的历史存在为条件（`HapMode.goes_on`；历史由 IV-VII-C 给出）。只涉及前端的请求方向；函数模型由阅读源码得到，没有新增 C 证明；转发与后端没有覆盖

<!-- entry results-proved 1447 -->
- IV311–IV330（IV-VII-C）：HAProxy 在一条连接上读取任意多个请求时，每个后面还有请求的请求都满足 RFC 9112 §9.3 的持久条件，这是结论而不是前提（`HapServer.kept_reqs_persist`）；HF 的服务器有一条运行恰好取走这些请求，每个请求之后的位置与剩余字节都和 HAProxy 的缓冲区相同（`HapServer.hap_server`、`HapServer.hap_conform`）。每次复用的连接模式历史由流的运行构造（`HapStream.tracked`）；标签机的 `close`、`keep-alive` 与版本标志等于参考标志，以字段值函数的合同为条件（`HeadMain.mach_flags`）。nginx 一侧相同的条件必须另加。请求限于 HTTP/1.1；HTTP/1.0 带 `keep-alive` 时，请求侧保持连接判定与 HF 的代理持久条件有差异，实际复用尚未证明（`HapHFConn.old_client`）。连接模式的函数模型由阅读源码得到；不涉及响应内容、转发与后端

<!-- entry results-proved 1448 -->
- IV331–IV350（IV-VII-D）：HS 的请求方向安全性质转移到 HAProxy 的一条连接，请求数任意有限。观察只由 HAProxy 收到的字节数与缓冲区长度构造，它等于一条合法 HF 连接运行的观察，因此没有链式走私，且每个完成的请求都已完整写出（`HapSafe.hap_safe`）。没有剩余输入，或剩余输入是后续请求的开头且没有越过 `close` 时，客户端运行由定理给出（`HapSafe.hap_safe_texts`）。给定写方划分时，不经过 HF 也得到同一结论，且不需要连接模式与连接标志的证据（`HapSafe.hap_safe_direct`）；存在不符合持久连接义务、但边界安全的模型执行（`HapSafeWit.mode_free`）。只涉及客户端与 HAProxy 之间的一跳；IV-VII-C 的可信前提仍然适用

<!-- entry results-proved 1449 -->
- IV351–IV362（IV-VII-FINAL）：HAProxy 连接级结论的冻结，没有新增定理。核心引用为 `HapMany.hap_conn`、`HapServer.hap_conform`、`HapSafe.hap_safe` 与 `HapSafe.hap_safe_direct`；`HapServer.ConnM` 推出 `HapMany.Conn`，反方向为假（`HapSafeWit.mode_free`，是较弱的调用者模型的反例，不是真实 HAProxy 的行为）。给出 HAProxy 到 nginx 的组合所缺的最小语义：转发决定、后端写出与后端连接上的排列

<!-- entry results-proved 1450 -->
- IV363–IV382（IV-VIII-A）：HAProxy 转发一个请求的两个环节，转发决定 D 与写出 W，是读源码得到的函数模型。对它们证明：输出由严格 RFC 语法读成恰好一个请求，满足 `ser_ok`，方法、目标、正文与保留字段的值和次序同客户端请求相同（`HapForward.forward`）；任何部分输出都是完整输出的前缀（`HapOutput.written_prefix`）。输出写成 `名称: 值`，不在 `H1Ser.ser` 的像里（`HapOutput.w_not_ser`）

<!-- entry results-proved 1451 -->
- IV383–IV394（IV-VIII-B1）：nginx 的双请求读取与直接边界安全推广到任意两个合法的请求文本（`NgxTwoHS.ngx_two_texts_continuous`、`NgxTwoSafe.text_safe_direct`），原来关于 `ser q` 的定理成为特例。由此 HAProxy 函数模型写出的字节可以原样作为 nginx 的输入（`HapNgx.hap_ngx_two`），前提是后端连接上的字节按这个次序排列

<!-- entry results-proved 1452 -->
- IV395–IV412（IV-VIII-B2）：HAProxy 一条后端连接的函数模型（附着、写入缓冲区、发送、出错、分离、复用）。对任意有限运行与任意多个请求证明：内核接受的字节是若干完整请求首尾相接，再加至多一个真前缀，每个完整请求合法并对应一个客户端请求（`HapBackConn.hap_sent`）。连接复用的条件取自源码，不是假设

<!-- entry results-proved 1453 -->
- IV413–IV442（IV-VIII-C）：一条客户端连接上的两个请求经过 HAProxy 的函数模型后，由 nginx 在同一条连接上接受，三组结论分别成立：方法、目标、版本、正文与双方保留的字段对应（`HapToNgx.content`）；边界恰好是 HAProxy 实际写出的文本长度（`HapToNgx.boundaries`）；每个接受的请求追溯到唯一的客户端请求序号，不重复，次序保持（`HapToNgx.origins`），两个内容相同的请求也能区分（`HapToNgxWit.post_twice`）。两个请求完整到达由 nginx 的接受推出，不是前提（`HapToNgx.covers`）。流从客户端连接到后端连接的调度规则仍是前提

<!-- entry results-proved 1454 -->
- IV443–IV456（IV-IX-A）：HAProxy 与 nginx 之间的连接也是一条 HF 连接运行。HF 客户端写出的恰好是内核从 HAProxy 接受的字节，HF 服务器从 HAProxy 的实际文本中取走两个请求，每次停在 nginx 停下的位置（`HapToNgxHF.second_hop_run`）。所需的持久条件不是前提：后端连接被复用时，前面的每个请求都允许连接保持，由复用条件与 `Connection` 的重写推出，请求数任意（`HapKeep.reused_persists`）。第一跳与第二跳的 HF 运行并列成立，取走的请求内容与来源对应（`HapToNgxHF.both_hops_run`）。为此 nginx 到 HF 的定理推广到任意合法文本（`NgxTextHF.ngx_texts_taken`）。这不是完整的 HF 代理运行，不涉及响应

<!-- entry results-proved 1455 -->
- IV457–IV486（IV-IX-B）：HAProxy 的函数模型与 HF 对代理转发请求的 18 项义务（`HFProxy.FwdReq`）逐项核对。十项对任何配置都成立（`HapRules.rules_kept`、`HapRules.rule_length`），三项给出条件，四项有已证明的差异：不加 `Via`、不更新 `Max-Forwards`、保留 `Connection` 点名的字段、`Host` 被点名时仍保留。请求的 `Via` 中没有该代理时，任何配置都不满足 `FwdReq`（`HapRules.never_forwarded`）；对满足 `HapRules.Simple` 的请求与代理配置，在输出记录中补充该代理的 `Via` 成员后，`FwdReq` 的全部义务成立（`HapRules.only_via`），这是对请求记录的结论，不是另一条运行。结论适用于第二跳 HF 运行取走的两个请求（`HapToNgxRules.hop_sent`）。边界安全不以这些义务为前提，也推不出完整的 `FwdReq`；没有逐项证明独立性。这些差异以 HF 的形式化为参照，不是对真实部署或 RFC 不符合的结论

<!-- entry results-proved 1456 -->
- IV487–IV500（IV-IX-FINAL）：HAProxy 到 nginx 请求方向闭合。对同一组两个请求与同一条第二跳 HF 运行，内容、边界、来源、次序、持久条件与边界安全同时成立（`HapToNgxFinal.request_direction`）。同一条运行可以边界安全而两个请求都不满足 HF 的完整转发义务（`HapToNgxFinal.safe_not_forwarding`），所以逐跳验证消息边界不能替代对中间组件转发行为的验证；没有逐项证明每条义务与边界安全独立

<!-- entry results-proved 1457 -->
- IV501–IV530（IV-X-A）：HAProxy 函数模型的执行自身给出 SD-II 所需的转发记录。记录由附着步骤产生，不参考下游的读取；以 `FwdCorr` 为对应关系，`RHop2.FwdC` 的前三项对任意有限个请求成立，未发送、部分发送与未被读取的请求都在内（`HapFwdC.req_fwdc`）。转发记录与上游写方记录必须在同一处截取（`HapFwdC.cut_together`）。以相等或 HF 的 `FwdReq` 为对应关系时一般不成立。编号层面的关联仍依赖流的调度规则（IV-O390），响应方向没有涉及

<!-- entry results-proved 1458 -->
- IV531–IV560（IV-X-B）：在 HAProxy 到 nginx 的同一次执行上，已完成的读取在两跳上与写入一致，中间的请求转发也一致（`HapReqC.request_history`），即 SD-II `HCC2` 的请求部分。第一跳对任意有限个请求成立，客户端多写的请求允许存在；第二跳中 nginx 完成的读取是两个。未完成的读取没有被模型记录，定理给出它的充要位置条件，不默认为空。对合法的请求，`FwdCorr` 保持定界、目标与列出的转发决定，不能决定持久性，也不约束 `Upgrade`、`TE` 与带下划线的字段（`HapFwdKeeps.decisions_kept`、`HapFwdKeeps.persistence_open`）。响应方向没有涉及

<!-- entry results-proved 1459 -->
- IV561–IV590（IV-X-C1）：HAProxy 函数模型中响应的归属与回传。响应属于哪个请求由流的身份、连接上的附着关系与流的响应通道推出，不比较内容；回传总沿请求转发关系进行（`HapRelay.relay_forwarded`），次序保持。在服务器接口之下（已生成的响应与消息的一个前缀按次序逐一对应），回传的响应就是为该消息生成的（`HapRespSrc.relay_source`），两个请求的执行上得到有条件的完整 `HCC2` 与 SD-II-R-IV 的 `Cons4`（`HapRespObs.history`、`HapRespHop4.cons4`）。写给客户端的响应内容没有模型，HCC v1 候选尚未适配

<!-- entry results-proved 1460 -->
- IV591–IV610、IV621–IV629（IV-X-C2）：从 nginx 的响应生成到客户端的读取。nginx 的响应与它接受的请求按序逐一对应，由请求对象与写出事件推出（`NgxRespGen.gen_source`），IV-X-C1 的服务器接口因此成为定理（`NgxServed.served_made`）。HAProxy 写给客户端的字节是读到的响应的函数，按 RFC 9112 读取的客户端读回 nginx 生成的状态码、正文与字段（`NgxToClient.relayed_read`）。内容相同与不同的两类执行在 SD-II 的观察中相同，所以观察不确定内容，内容保持单独陈述，并以 IV-O399b 为条件。限于两个请求与定长的单个最终响应，两个程序都是源码阅读得到的函数模型

<!-- entry results-proved 1461 -->
- IV611–IV620、IV629–IV630（IV-X-C2 之二）：两个实现的双向执行按 HCC v1 冻结入口观察并判定。在写明的前提下，观察良构（`HccLife.hcc_wf`）；一致性与完整性各有充要条件（`HccLife.hcc_consistent`、`HccLife.hcc_complete`）；全部响应都是回传的、目标都能识别时判定是 `Safe`（`HccLife.hcc_safe`），能够构造的观察中含 HAProxy 自己生成的响应时是 `Gap`（`HccLife.hcc_gap`），两者都有见证。最终关口取有条件的成功：前提 P1 至 P9 中有源码阅读得到的函数模型，不是 C 代码满足 HCC v1 的证明

<!-- entry results-proved 1462 -->
- IV631–IV660（IV-X-C3）：宣布关闭的响应是它所在连接上的最后一个，nginx（`NgxClose.ngx_last`）与 HAProxy（`HapClose.hap_last`）各有一个定理。两者由同一个程序状态推出：它既决定响应头写什么，也决定连接能否复用，步骤不读取先前的响应。HCC v1 的判定因此不再以 IV-O404 为前提（`HccClose.closed_observed`），结束标志改由控制记录给出（`HccClose.end_ctl`）。新增两条由源码阅读得到的状态前提 IV-O406、IV-O407；每条规则单独去掉都有反例

<!-- entry results-proved 1463 -->
- IV661–IV690（IV-X-D1）：HCC v1 的主定理不再以请求编号与流的对应（IV-O390）、流与响应通道的身份（IV-O393）、nginx 两套模型的编号对应（IV-O401b）为前提（`HccJoint.joint_observed`）。nginx 的请求解析与响应控制是同一次执行的两个投影（`NgxJoint.control`、`NgxJoint.two_exec`）；HAProxy 的每次指针执行都能补上流与请求的编号（`HapPtr.simulated_log`）。取代三条编号对应的是关于当前对象与当前指针的步骤前提 IV-O408 至 IV-O410，依据是源码阅读。补上 HEAD 与 POST 的双向见证（`HccJointWit.head_both`）

<!-- entry results-proved 1464 -->
- IV691–IV720（IV-X-D2）：HCC v1 的两个未完成读取 `ip` 由 HAProxy 与 nginx 自己的解析状态算出，已到达但没有读取的字节不计入（`HapPartial.hap_ip`、`NgxPartial.ngx_ip`）。区间非空、在写方的下一条消息之内都是定理（`HccPartial.client_reading`、`HccPartial.server_reading`），因此主定理不再以 IV-O391、IV-O392 为前提（`HccPartial.partial_verdict`）。同一次执行的不同编号给出相同的判定（`HccPartial.numbers_free`）。新增前提 IV-O411：HAProxy 仍在等待的头部解析没有越过第一个空行，对标签机已证明（`MachStop.mach_stops`）

<!-- entry results-proved 1465 -->
- IV721–IV740（IV-X-D3-A）：同一个请求可以有多个响应事件，已经发生的最终响应归属仍然唯一。nginx 生成的 `100 Continue` 由 HAProxy 回传给同一个请求（`HccInterim.relayed_for`），事务不提前结束（`HapInterim.stays`），客户端在最终响应之后才进入下一个请求（`HccInterim.client_events`）。两个程序的事件只由连接上的字节对应，前提不比较编号（`HccInterim.matched`）。含 100 的观察由冻结的 HCC v1 直接判定（`HccInterim.interim_observed`）。代理自己的回答与回传的响应属于同一请求时，HCC v1 没有记录方式（`HccExpand.mixed_hcc`）。新增源码阅读前提 IV-O412、IV-O413

<!-- entry results-proved 1466 -->
- IV741–IV770（IV-X-D3-B1）：HAProxy 在请求到齐之前就转发定长请求的头部与已取得的正文。写出的正文是已取得正文的前缀，属于当前请求，次序不变，这由模型步骤推出，不是前提（`HapFeedOut.body_prefix`、`HapFeedSrc.feed_source`）。请求到齐后，终态对应 IV-X-D3-A 的一个执行，沿用 HCC v1 的判定（`HapFeed.projection`、`HccFeed.feed_observed`）。见证中的客户端在 HAProxy 的输出含有上游的 100 之后才发送正文（`HccFeedWit.waits_run`）

<!-- entry results-proved 1467 -->
- IV771–IV800（IV-X-D3-B1-R）：定长请求的正文在头部之后才到达 nginx 时，读完它之后仍可在同一条连接上处理下一个请求，下一个请求恰好从上一个请求的结尾开始。正文读取、消费与剩余字节的关系由程序步骤推出，不是前提（`NgxLate.reader_exact`、`NgxLateNext.exchange`、`NgxLateNext.exchange_text`），已取得的字节序列相同时，分段方式不改变交接结果（`NgxLateNext.same_next`）。先前的响应归属、读取区间与 HCC v1 判定继续适用（`NgxLateRun.brought`、`HccLate.late_observed`）。见证中两个请求在同一条后端连接上各自等到 100 才发送正文（`HccLateWit.both_wait`）。新增源码阅读前提 IV-O418

<!-- entry results-proved 1468 -->
- IV801–IV830（IV-X-D3-B2-A）：nginx 在请求正文到齐之前就写出最终响应时，该响应仍属于当前请求（`NgxEarly.attributed`）。已完成请求的正文，每个字节都被处理或都被丢弃；未完成请求中尚未取走的字节没有去向的记录，关闭连接也不会把它们改记为丢弃（`NgxFate.fate_past`、`NgxFate.fate_open`）。只有整个正文取走之后，连接才会交给下一个请求（`NgxFate.reuse_done`）。HAProxy 已写完请求时 HCC v1 能承接（`HccEarly.early_observed`）；请求未写完、且没有连接级响应时，如实的记录不可能是 `Safe`（`HccLess.safe_needs_message`），这是交给 SD-II 的缺口（IV-O415a）。见证给出提前响应、随后丢弃正文、关闭与复用四种执行（`HccEarlyWit.early_runs`）。新增前提 IV-O419（限已审查的处理器路径）、IV-O420a 与 IV-O420b

<!-- entry results-proved 1469 -->
- IV831–IV860（IV-X-D3-B2-B）：HAProxy 回传给客户端的响应属于哪个客户端请求，在请求正文还没有到齐时也已证明，不要求任何一方读完或写完它，对任意有限多个请求成立（`HccWhose.whose`）；内容相同的响应按编号区分（`HccWhose.whose_apart`）。剩余正文的每个字节恰好处于未到达、未读取、已读未取走、延迟关闭时丢弃四种状态之一（`HccOctets.where_is`），延迟关闭丢弃的字节确实到达过（`HccOctets.lost_came`），关闭之后已有的归属记录不再改变（`HccOctets.closed_run`）。一次含两个提前回答的请求的完整执行（`HccEarlyRun.run_all`）提取为 HCC-X v0.1 的观察：在 HAProxy 到 nginx 一跳上，正文随后被丢弃、连接复用时是 `Safe`，进行中与刚关闭时是 `Gap`，关闭后的所有状态都不是 `Safe`（`HccXRun.run_seen`、`HccXRun.closed_never_safe`）。没有新增编号前提

<!-- entry results-proved 1470 -->
- IV861–IV890（IV-X-D3-B2-C）：在 HAProxy 到 nginx 一跳上，执行域内任意执行、任意时刻、任意多个请求的 HCC-X v0.1 观察都不是 `Viol`（`HccXSafe.never_viol`）；nginx 完成的请求个数等于 HAProxy 生成的消息个数、并且每个消息编号的最终响应都已被 HAProxy 读到时，观察是 `Safe`，否则是 `Gap`（`HccXSafe.settled_safe`、`HccXSafe.safe_iff`、`HccXSafe.two_verdicts`）。这个条件只要求数量相等与编号覆盖，两侧边界与内容的一致由执行推出。两次执行的九个状态是见证（`HccXSafeWit.verdicts`）。没有新增编号前提

<!-- entry results-proved 1470 -->
- IV891–IV920（IV-X-E1）：客户端经 HAProxy 到 nginx 的完整两跳。两跳观察与 HAProxy 的转发记录由同一次执行提取，执行域内任意执行、任意时刻、任意多个请求的 HCC-X v0.1 两跳判定都不是 `TViol`（`HccTwoSafe.two_never_viol`）；第二跳已完成、客户端开始的请求都已转发、并且每个请求的最终响应都已被客户端读出时，整链是 `TSafe`，否则是 `TGap`（`HccTwoSafe.two_safe`、`HccTwoSafe.two_safe_iff`）。每个响应经由哪条消息回到哪个客户端请求由执行推出（`HccTwoSafe.proxy_evidence`）；两个内容相同的请求，只对调转发记录就得到 `TViol`（`HccTwoWit.reuse_two`）。没有新增编号前提，没有证明执行最终会完成

<!-- entry results-proved 1470 -->
- IV921–IV930（IV-X-FINAL）：IV-X 的结论合成一条定理 `HccTwoFinal.two_hop_final`，对域内执行的任一状态同时给出整链判定与转发记录。单跳与整链的关系：一般观察中，两跳各自 `Safe` 推不出整链 `TSafe`（`HccTwoFinal.hops_not_chain`）；在执行域内两者等价（`HccTwoFinal.chain_of_hops`），因为跨跳关联由同一次执行给出

<!-- entry results-proved 1470 -->
- IV931–IV940（IV-XI，语义差分试点）：IV-X 的每个静止状态，都能由 HF-X 代理执行加两条转换规则与一个关联条款得到，两跳观察完全相等（`DeltaFinal.state_cover`）。由与实现无关的协议定理 `DeltaTwo.two_safe` 得出这些状态安全，不用 IV-X 的安全定理，v0.1 与 v0.2 判定都成立（`DeltaFinal.state_safe`）。标准的通信语义本身不约束代理把响应还给谁：线上相同的两条执行，一条安全，一条违反（`DeltaWit.crossed_run`）。只覆盖静止状态，边界是精确的（`DeltaClauses.covered_iff`）；这一个实例没有显示证明上的净节省
- IV941–IV950（IV-XII-A，独立于安全定义的执行语义）：IV-X 的一次运行中，客户端到 HAProxy、HAProxy 到 nginx 两条连接各有一条带读取进度的 HF-X 执行，请求与响应两个方向都在内，不要求静止；程序继续运行时，两条执行从原处一起延伸，跨跳关联不变（`DeltaBoth.two_on`），不同的未来共用同一前缀（`DeltaBoth.two_fork`）。延伸要求途中每个状态都在域内，HAProxy 转发的请求不带 `Connection: close`。四种未来的例子 `DeltaForkEx.four_futures` 在 HF-X 层；实现运行上的例子中移动的只是客户端。HAProxy 记录的每个最终响应的来源，在可达状态上有状态转换与流对象给出的见证（`DeltaBoth.declared_actual`），还没有联系到给定的执行历史。证明不依赖任何 SD 定义，由脚本检查。三种延伸在 HF-X 中没有事件（`DeltaMute`），须排除；两条连接上事件的先后没有陈述
- IV951–IV960（IV-XII-B，响应执行语义）：IV-X 的模型加上响应方向的六个字段：HAProxy 与客户端检查到哪里，HAProxy 的输出写出多少，两条连接何时关闭、何时被观察到。去掉它们就是原来的运行，原来的每条运行也都能加上它们（`RplyPlus.path_down`、`RplyPlus.path_up`）。观察到关闭推出写方已经关闭且字节全部到达（`RplyPlus.eof_closed`）。在任意给定的执行历史中，每个标有来源的最终响应和每个 1xx，都由其中一步放进 HAProxy 的输出缓冲区，内容由同一历史中更早的一步读入同一个流对象（`DeltaPast.final_past`、`DeltaPast.interim_past`）；实际发送哪些字节没有说。两个读方的位置落在 HF-X 执行的确定区间内，解析器确认的终点就是生成的终点（`DeltaReply.up_looks`、`DeltaReply.down_looks`）。nginx 与 HAProxy 各自实际移动的非静止运行上，同一对执行依次延伸（`DeltaReplyWit.both_move`）。模型不含 HAProxy 在响应到齐之前就开始转发
- IV961–IV970（IV-XII-C，跨两条连接的联合执行）：对给定的实现历史，客户端到 HAProxy、HAProxy 到 nginx 两条 HF-X 执行有一个共同的先后次序，由历史的步骤给出，同一步内两条连接上的事件不排先后（`DeltaJoint.joint_there`）。历史延长时，已有的每个联合执行都能接着延长，原有的事件、先后与来源不变（`DeltaJoint.joint_on`）。从初始状态开始的历史中，响应的生成严格晚于读到它的来源（`DeltaJoint.source_first_start`），来源就是 IV-XII-B 在同一历史中找到的读入步骤（`DeltaJoint.joint_past_origins`）；每个字节的发送晚于它所属响应的生成，归属唯一（`DeltaJoint.sent_later`）；关闭与观察到末尾之后仍能延伸（`DeltaSent.d_step`、`DeltaSent.u_step`）。每一步须满足 `DeltaSent.DFol` 与 `DeltaSent.UFol`，它们排除 HF-X 没有事件的行为。已有联合执行证明覆盖先完成上游响应读取、再生成下游响应的执行域。它对响应流式转发尚无结论
- IV971–IV980（IV-XII-D，响应流式转发）：HAProxy 不等响应到齐就开始转发的实现模型。对每个可达状态，输出中的每个字节都有一次执行作来源见证，其中生成它的那一步之前，依据已经到达并被检查过（`RplyStream.made_at`）；归属在转发头部时决定，之后不变（`RplyStream.whose_stays`）；已生成、已发送、已收到的字节不因以后的关闭而改变（`RplyStream.delivered_stays`）。上游提前关闭有长度的响应时，客户端收到的部分不读成响应（`RplyStream.cut_told`）；由连接关闭定界的响应不论缺多少都读作完整（`RplyStream.until_reads`），后者没有两个程序合在一起的见证。原模型的执行都保留（`RplyStream.waits_too`）。HF-X 在生成响应时固定全部文本；保持已输出字节、共同执行前缀以及 `Unwritten` 时，它无法同时承接两个不同的正文延伸（`DeltaStream.no_follower`），所以联合执行只覆盖已完整转发的响应。分块正文不在范围内
- IV981–IV990（IV-XII-E，流式联合执行对应）：对任意给定的域内流式执行历史，都有对应的联合执行，其中正在转发的响应以“已开始、正文还在增加”的形式出现（`DeltaFlowJoint.sjoint_there`、`DeltaFlowJoint.way_open`）；历史延长时，已有的每个联合执行随之延长，原有的生成、来源、归属与决定的时刻不变，两种后续共用同一前缀（`DeltaFlowJoint.sjoint_on`、`DeltaFlowJoint.sjoint_fork`、`DeltaFlowJoint.exec_kept`）。流式执行的每一步对应哪些生成事件由两个状态决定（`DeltaFlowOn.flow_on`），正文到达之后才进入执行。给定历史上每个输出字节恰有一个生成步骤（`DeltaFlowJoint.octet_step`），每个响应的来源与决定时刻唯一（`DeltaFlowJoint.decided_one`、`DeltaFlowJoint.decision_moment`）。域 `DeltaFlowJoint.SDom` 是逐步的条件，没有证明每次执行都满足；使用 HF-X-G9 的接口（IV-O437），不含安全结论
- IV991–IV1000（IV-XII-F，为 SD 2.0 提取事实）：从实现历史与它的联合执行独立提取请求与响应的边界、归属、转发关联、来源、定界决定、发送、到达、读取、完成与中止（`DeltaFact.FactAt`），并映射到 SD 2.0 的事实（`DeltaFactTR.Facts_IV`、`DeltaFactTR.Deeds_IV`）。提取结果不依赖为历史选了哪个联合执行（`DeltaFactTR.facts_iv_free`），历史延长时原有事实保留（`DeltaFactTR.facts_iv_kept`）。HAProxy 对定长响应的定界决定只取决于请求方法与头部，域内任意两条历史读到同一头部时终点相同（`DeltaFirm.firm_response`，IV-O439 在当前域内解决）。没有证明这些事实满足 SD 2.0 的核心，不含安全结论
- IV1001–IV1015（IV-XIII，具体实现没有 SD 2.0 失步）：在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上，对执行域 `DeltaFlowJoint.SDom` 内的每条历史，无论是否完成、是否中止，从实现状态提取的行为都不构成 SD 2.0 失步（`DeltaNoDesync.haproxy_nginx_sd2_no_desync`）。五项核心（`DeltaNoDesync.iv_core`）、行为有依据（`DeltaNoDesync.iv_backed`）与消费有来源（`DeltaNoDesync.iv_sourced`）都已证明，不是前提；调用者不需要给出联合执行。写上线的字节、读完与读到一半的消息、转发与正在转发的响应都在行为中：读方自己的读取位置之前没有遗漏（`DeltaNoDesync.deeds_all_read`），每次转发都按编号指明哪个响应、来自哪个响应、回答哪个请求（`DeltaNoDesync.deeds_passed`、`DeltaNoDesync.deeds_passed_on`）。域内客户端只发送合法请求，不含畸形请求；不是关于真实部署的结论
- IV-R1–IV-R6（任意一对实现）：没有 SD 2.0 失步的证明中，从“消息位置、读写边界、交换身份、转发来源及关闭行为满足规定的结构一致性条件”到结论的部分与实现无关（`DeltaReuse.no_desync_any`）；加入写方放弃没写完的请求之后也成立（`DeltaGiveUp.no_desync_up`）。换一对实现时，要重做的是从状态提取事实、证明 `DeltaLaid.Laid` 的 18 个条款、部分读取的两个条件与提取的完整性。这不是关于 nginx + nginx 的安全结论
- IV1027–IV1042（IV-XIV-B，任意字节的客户端）：客户端可以在一条连接上写出任意字节，HAProxy 接受其中的请求，或者拒绝并写出自己的错误响应。对这个执行域内的每条历史，HAProxy 到 nginx 一跳、以及转发与回传的归属没有 SD 2.0 失步（`DeltaAnySafe.any_no_desync`）；客户端到 HAProxy 的请求方向对任意客户端**不作结论**，仍只有 IV-XIII 对合法客户端的定理。HAProxy 写给 nginx 的每条消息恰好是严格语法的一个请求（`DeltaAnyText.texts_any`）。旧执行域包含在新执行域中，观察一致（`DeltaAnyOld.old_wide`、`DeltaAnyOld.old_deeds`）；有可达的新执行：第一个请求被转发并应答，第二个被拒绝，nginx 没有收到它的任何字节（`DeltaAnyWit.refused_run`）。函数模型上的结论
- IV1043–IV1052（IV-XIV-D1，总长未知的请求）：正在转发、末尾尚未决定的请求可以用事实表示，已消费、已写出、已生成、最终确定四种位置分开。对任意一对实现，四项前提（`Laid_g`、两个方向部分读取的对应、关闭发送方向之后不再写出）足以得到没有 SD 2.0 失步（`DeltaPend.no_desync_g`），原有的事实与结论是其中一种情形（`DeltaPend.no_desync_before`）。这样的状态在 HAProxy 的读取模型中可达（`DeltaPendWit.unknown_reached`）。这一轮没有扩大 HAProxy + nginx 的执行域
- IV1053–IV1062（IV-XIV-D2-A，分块请求）：HAProxy 边读边转发一个分块请求、nginx 读取它。nginx 读完时，HAProxy 已写完并结束在同一位置，这由两个程序各自的步骤推出（`DeltaChunkRun.read_whole`）；执行域内的每条历史，HAProxy 到 nginx 一跳以及转发与回传的归属没有 SD 2.0 失步（`DeltaChunkSafe.chunk_no_desync`），已建模的行为提取没有遗漏（`DeltaChunkAll.c_octet`）；末尾没有决定的中间状态可达，既可以读完，也可以被放弃（`DeltaChunkWit.both_ways`）。限制：分块请求是连接上的最后一个请求，它的响应与后面的请求见下一条；客户端的请求方向不作结论。函数模型上的结论
- IV1063–IV1072（IV-XIV-D2-B，分块请求之后的连接）：一条保持的连接上有任意有限个请求，每个按长度定界或分块，响应可以在正文到齐之前写出。nginx 读完的第 n 个请求就是 HAProxy 写出的第 n 个，起点与终点相同，下一个从这里开始（`DeltaSeqAll.seq_took`、`DeltaSeqAll.seq_next`）；每个响应都属于 nginx 为之写出它的那个请求（`DeltaSeqAns.answers`）；HAProxy 到 nginx 一跳以及转发与回传的归属没有 SD 2.0 失步（`DeltaSeqWide.either_no_desync`）；有连续两个请求与中途放弃的可达见证（`DeltaSeqWit.three_moments`、`DeltaSeqWit.and_given_up`）。其中两项限制由下一阶段处理：执行域是并集，分块正文中间的位置没有结论。客户端的请求方向不作结论。函数模型上的结论
- IV1073–IV1084（IV-XIV-D2-B2，统一的执行）：nginx 停在分块正文中间时，位置在 HAProxy 写出的同一个请求之内，已取出的内容是它的前段（`DeltaSeqAll.seq_inside`）；客户端按严格语法写出的任意有限个请求，HAProxy 读出的末尾、内容与 trailer 相同（`DeltaClientRow.row_ends`、`DeltaClientRow.row_says`），带一个关于 trailer 解析器的可信前提；连续请求、随到随转发的响应与 HAProxy 的拒绝可以出现在同一条历史中，没有 SD 2.0 失步（`DeltaMixSafe.mix_no_desync`），有可达见证（`DeltaMixWit.three_moments`）。限制：在统一的执行域中，写给客户端的字节都算已交付（IV-O460）；响应方向的分块不在内。函数模型上的结论
- IV1085–IV1095（IV-XIV-D2-C1，客户端实际接收）：代理生成、实际写出、客户端收到与确认是四个不同的位置，连接两端可以在任何时刻结束，与连续请求、随到随转发的响应、HAProxy 的拒绝在同一个执行模型中；在不限制客户端发送字节的条件下，已覆盖的后端通信及代理转发归属没有 SD 2.0 失步（`DeltaRecv.recv_no_desync`），这一条不包含客户端对响应的使用。客户端用自己的解析器读到一部分的响应，恰好是 HAProxy 写出的某一条的一部分，并属于客户端数到的请求；登记这些读取之后仍没有失步（`DeltaCliRead.cli_no_desync`），前提是 HAProxy 自己的响应文本对客户端的方法是一条合法响应（IV-O462），且它发出的方法与客户端相同（IV-O463）。有响应中途停止的可达见证（`DeltaCliReadWit.reads_in_part`）。响应方向的分块见下一条。函数模型上的结论
- IV1096–IV1105（IV-XIV-D2-C2，完整读取、分块响应与代理自产响应，评审为 B+）：nginx 以分块写出响应，HAProxy 边读边以自己的分块转发，任何时刻读到的内容都是 nginx 写出内容的前段（`DeltaMixJoint.now_in`），响应的归属保持。它与连续请求、分块请求、流式响应、拒绝、客户端部分接收在同一个执行模型中，没有 SD 2.0 失步（`DeltaRecv.recv_no_desync`）。客户端读完整条响应也有登记，读完的恰好是 HAProxy 的一条响应（`DeltaCliWhole.whole_there`、`DeltaCliWhole.whole_no_desync`），前提与 D2-C1 相同。有部分转发、转发完整与中途停止的可达见证（`DeltaRespWit.chunks_whole`、`DeltaRespWit.chunks_cut`）。在目前审查的出厂配置及响应生成路径中，尚未确认存在分块响应的可达执行。分块响应证明属于扩展模型覆盖（IV-O466）；分块响应的 trailer 不在内。HAProxy 自产响应对客户端的方法合法这一前提，由源码事实推出（`DeltaOwnText.own_from`），条件之一是由连接直接拒绝的请求不是 `HEAD`。不满足时保留 IV-F43（`DeltaOwnWit.head_refused`）：函数模型中可达的响应消息边界不一致见证，实际软件行为尚未确认，跨事务影响尚未建立。它登记为 HAProxy 相对标准语义的 D 类差分 HP11（[`delta-i.md`](delta-i.md)）。函数模型上的结论
- IV1106–IV1111（IV-O463、IV-O459，已关闭）：客户端写出合法请求时，HAProxy 为它的第 i 个请求写出的消息以同一个方法开头（`DeltaMethRow.row_tells`），所以客户端读取的定理不再以 `Tells` 为前提。nginx 接受的请求与客户端写出的对应请求，方法、目标、正文与双方都保留的字段相同；正文只读到一半时是前段（`DeltaCarryNgx.through_whole`、`DeltaCarryNgx.through_part`），而且客户端确实写出了这个对应的请求（`HcThere.whole_there`、`HcThere.part_there`）。例外：同一串客户端字节上存在某次执行，HAProxy 拒绝了这个分块正文时，读到一半的内容不作结论（IV-O468）。函数模型上的结论，见 [`delta-iv-c.md`](delta-iv-c.md#iv)
- DELTA-IV-C（客户端、HAProxy 与 nginx 按 SD 2.1，评审为 A−）：HAProxy 与 nginx 之间的连接满足五项义务，并且每个可达状态都由符合要求的步骤到达；这是两件分开证明的事，合起来得到这条连接没有失步，两端边界一致与响应来源都由模型推出（`HcUp.up_duties`、`HcUp.up_reached`、`HcUp.up_conn`）。整条链路上，唯一可能的失步是客户端对响应边界的看法不同（`HcHop.hop_only`）；读写都符合 RFC 9112 的客户端没有失步，前提是 HAProxy 自产响应对请求的方法合法（`HcCut.strict_client`）。IV-F43 不满足这个前提，那里响应边界失步，而客户端使用的每个字节仍属于正确的请求（`HcHop.head_hop`、`HcWit.head_link`）。函数模型，一条客户端连接，一条上游连接；见 [`delta-iv-c.md`](delta-iv-c.md)

<!-- entry roadmap-done 1990 -->
| 具体实现验证 IV-I（IV01–IV10） | 完成：版本基线与继承义务清单；P3-O44、P3-O45、PES-O50-1 至 O50-3 的类型复核；`R_hap` 的 `ViewAgree`；可复用的后端读取器证据 `BackReader`；`RAcc`、`SysC`、`KA` 的审计与消去；双实现组合的 PES 性质传递与两请求联合见证（PES 部分已退役，见 [`history.md`](history.md)）。下一步 IV-II（nginx 源码到 `IStep`）、IV-III（HAProxy 源码到 `IStepH`） | [`iv-v1.md`](iv-v1.md) |

<!-- entry roadmap-done 1995 -->
| 具体实现验证 IV-II-A（IV11–IV20） | 完成：nginx 连接保持决策（N8k）的试点。依赖审计与 58 处赋值登记；`ngx_http_handler` 的 Clight 执行证明；关闭合同实例化到 `LocalContracts`与连接级证据；N8k 拆成两行机器证明与两行人工审查。同时统一 PES-O50-4 的状态（IV-F01），写明参考读取器替换的边界（IV-F02）。下一步 IV-II-B（其余局部合同，先做 N8i） | [`iv-v2.md`](iv-v2.md)、[`iv-reference-reader.md`](iv-reference-reader.md) |

<!-- entry roadmap-done 1997 -->
| 具体实现验证 IV-II-B1（IV21–IV30） | 完成：头部处理合同 N8i 拆成两行机器证明、一行前提与两行人工审查；32 行处理函数表与源码双向核对；M11 接到 `NgxReq.handle`；`HandR` 与 `CloseR` 都换成程序侧关系。同时登记跨构建边界（IV-F03），自动报告区分局部判定、字段保持与最终关闭（IV-F04）。下一步 IV-II-B2 | [`iv-v3.md`](iv-v3.md) |

<!-- entry roadmap-done 1998 -->
| 具体实现验证 IV-II-B2（IV31–IV40） | 完成：N8j 改为机器证明，拆出一行机器证明与两行人工审查；`TgtR`、`HandR`、`CloseR` 都是程序侧关系。同时登记处理函数合同的跨构建边界（IV-F05），头部处理的状态更新改为从后置条件推出，剩余的框架条件单独登记（IV-F06）。下一步 IV-II-B3（Host 检查与 `process_host` 的完整合同）、IV-II-B4（其余处理函数与 `process_request_header`）、IV-II-C（调用循环、状态传递与局部合同的组合） | [`iv-v4.md`](iv-v4.md) |

<!-- entry roadmap-done 1999 -->
| 具体实现验证 IV-II-B3（IV41–IV50） | 完成：Host 合同 N8d 改为一体化构建中的机器证明；`ngx_http_process_host` 的函数体证明；N8i2 缩减为两个处理函数。同时更正两个定理的适用域表述（IV-F07），把跨构建边界从局部合同移到组合结论（IV-F08）。下一步 IV-II-B4（其余处理函数与 `process_request_header`）、IV-II-C | [`iv-v5.md`](iv-v5.md) |

<!-- entry roadmap-done 2000 -->
| 具体实现验证 IV-II-B4（IV51–IV60） | 完成：N8f 改为一体化构建中的机器证明，拆出环境前提 N8f3 与人工审查 N8f4；N8i2 删除；五个局部合同同时实例化（N8q）。同时登记服务器名的状态对应缺口（IV-F09），区分三种非空性（IV-F10）。下一步先评估 IV-II-C（调用组合与状态保持）的必要范围 | [`iv-v6.md`](iv-v6.md) |

<!-- entry roadmap-done 2001 -->
| 具体实现验证 IV-II-C1（IV61–IV70） | 完成：最小共享请求状态与联合精化（N8r、N8r1）；N8i6 改为机器证明，N8i4、N8f4、N8j2、N8k2 缩小到调用者的行为。同时 User-Agent 的合同参数取实际的值（IV-F11），`seen` 替换的字段不影响连接模型（IV-F12）。下一步 IV-II-C2（调用循环与连接级精化），然后是 IV-II-FINAL（nginx 的结论与可信基审计，nginx 到此停止） | [`iv-v7.md`](iv-v7.md) |

<!-- entry roadmap-done 2002 -->
| 具体实现验证 IV-II-C2-A（IV71–IV80） | 完成：实现语义、实现观察、候选适配三层分开，依赖由 `scripts/check-iv-layers.py` 检查（IV-F13、IV-F14），前两层独立构建；`rq_srv` 的抽象登记为 N8t2（IV-F15）；`allow_connect` 等成为配置参数（IV-F16）；结局、观察与从字节流开始的运行有了独立定义。下一步 IV-II-C2-B（调用循环与跨调用的状态精化），然后是 IV-II-FINAL（nginx 实现语义与可信基审计）、IV-III（HAProxy 的独立实现语义）；IV-IV 视候选理论的进展决定 | [`iv-v8.md`](iv-v8.md) |

<!-- entry roadmap-done 2003 -->
| 具体实现验证 IV-II-C2-B（IV81–IV90） | 完成：独立定义的调用者及其到 `WRun` 的条件性精化（N8u）；请求行与头部循环的步骤从 VST 合同推出（N8u1）；N8o1–N8o4 由人工审查改为机器证明，N8i4、N8f4、N8j2、N8k2、N8o5 缩小。阶段结论的条件写明（IV-F17、IV-F18）；字节流运行的一般存在性与确定性登记为未证明（IV-F19，N8u2）。下一步建议做 nginx 的阶段性闭合评审（IV-II-FINAL），再决定是否转向 HAProxy 的独立实现语义（IV-III） | [`iv-v9.md`](iv-v9.md) |

<!-- entry roadmap-done 2004 -->
| 具体实现验证 IV-II-FINAL（IV-F20–IV-F27） | 完成：nginx 阶段性闭合。结束方式分为正常完成、协议拒绝、配置上限、环境中断与未分类退出；`Answers` 拆分，剩余前提登记在 N8i4，未分类退出登记为 N8u3；从合同到 `WRun` 的组合定理与条件表；剩余前提、可信基、覆盖矩阵、给候选研究线的接口说明；版本基线 nginx 实现语义 1.0。此后不再主动加深 nginx 的证明。下一步 IV-III（HAProxy 的独立实现语义） | [`iv-final.md`](iv-final.md) |

<!-- entry roadmap-done 2005 -->
| 具体实现验证 IV-III-A（IV-F28、IV91–IV100） | 完成：HAProxy 已有材料清点、依赖审计、三层划分、版本基线 0.1、原生请求状态、Content-Length 与 size 行的证明接口、阶段结果与观察、不含候选的独立构建（H8l、H8m）；清点出四处原来没有单独登记的缺口（H8k1–H8k4）；覆盖矩阵与缺失合同的优先级；基线哈希保留字符串字面量，算法版本与语义版本分开。下一步 IV-III-B1（头部标签机）、IV-III-B2（正文阶段的 C 合同） | [`iv-hap-v1.md`](iv-hap-v1.md) |

<!-- entry roadmap-done 2006 -->
| 具体实现验证 IV-III-B1（IV-F29–IV-F32、IV101–IV110） | 完成：`h1_headers_to_hdr_list` 的标签机满足 `StagesOk`，每个缓冲区恰好有一个结果，并与 C 代码的定理连接（H8k3 由未完成变为机器证明）；部分正确性、关系非空、输入覆盖、结果唯一写成四个独立性质；审计新登记 H8k5（等待之后的续读）、H8k6（正文错误的准确位置）、H8k7（返回时缓冲区里的字段内容）；HAProxy 实现语义版本 0.2。下一步 IV-III-B2（正文阶段的 C 合同），然后 IV-III-C（调用者与请求状态）、IV-III-FINAL（闭合） | [`iv-hap-v2.md`](iv-hap-v2.md) |

<!-- entry roadmap-done 2007 -->
| 具体实现验证 IV-III-B2（IV-F33–IV-F35、IV111–IV120） | 完成：正文的 C 函数 `h1_parse_msg_data`、`h1_parse_msg_chunks`、`h1_parse_chunk`、`h1_parse_chunk_size`、`h1_skip_chunk_crlf` 在环形缓冲区上的 VST 证明；一次调用是实现语义的有限步，接到请求的运行与已有观察定理（H8g 由未完成变为机器证明）；头部标签机不会同时留下两个正文标志；六个被调函数的规范登记为 H8k8；H8k4、H8k6 缩小；HAProxy 实现语义版本 0.3。下一步 IV-III-C1（续读与字段保持）、IV-III-C2（调用者与联合运行）、IV-III-FINAL（闭合） | [`iv-hap-v3.md`](iv-hap-v3.md) |

<!-- entry roadmap-done 2008 -->
| 具体实现验证 IV-III-C1（IV-F36–IV-F38、IV121–IV130） | 完成：头部解析的恢复调用有了独立的增量语义，原始输入、当前缓冲区、交付的字段分开；完成的调用是对当前缓冲区的完整解析，并接到 `HapRun`（H8k9）；没有改写时与一次调用一致；返回时 C 内存中的起始行与字段已证明（H8k7 变为机器证明）；延迟拒绝与非幂等改写各有见证；H8k5 缩小；HAProxy 实现语义版本 0.4。下一步 IV-III-C2（调用者与联合运行）、IV-III-FINAL（闭合） | [`iv-hap-v4.md`](iv-hap-v4.md) |

<!-- entry roadmap-done 2009 -->
| 具体实现验证 IV-III-C2（IV-F39–IV-F41、IV131–IV140） | 完成：调用者 `h1_process_demux` 有了独立的语义（缓冲区、偏移、删除、拥塞、对端关闭），任意有限运行都与一个请求结果一致（H8k10；完整内容只对完成的请求）；正文调用从 C 合同导出；调用最多五步返回；五种结束分开，资源退出是非确定性的过近似；标签机上有完整运行与其余各种结束的见证（H8k11）；H8k4 缩小为“C 循环的每一趟就是调用者的一步”；HAProxy 实现语义版本 0.5。下一步 IV-III-FINAL（闭合） | [`iv-hap-v5.md`](iv-hap-v5.md) |

<!-- entry roadmap-done 2010 -->
| 具体实现验证 IV-III-FINAL（IV-F42–IV-F47、IV141–IV150） | 完成：HAProxy 阶段性闭合。资源退出命名并登记为过近似，正文合同的连接条件按来源分开；证明链、C 合同接口与剩余前提各汇总成一张表；解析完成的请求的接口 `Reports`、`QuietReports`、`Returned`，含原始字节与剩余输入的保证；每种正文、每种结束各有见证；HAProxy 实现语义版本 1.0。下一步 IV-IV | [`iv-hap-final.md`](iv-hap-final.md) |

<!-- entry roadmap-done 2020 -->
| 具体实现验证 IV-IV（IV-F48–IV-F50、IV151–IV160） | 完成：跨实现接口审计。输入与剩余字节、结束方式、增量解析、分段无关性、C 证明与可信前提逐项对照；同时引用两份语义的例子与检查；能力矩阵。IV 阶段性冻结：不启动 IV-V，由具体候选的需求按列出的条件重新打开 | [`iv-iv.md`](iv-iv.md) |

<!-- entry roadmap-done 2030 -->
| 具体实现验证 IV-V-A（IV161–IV170） | 完成：按 TD-Σ 的需要重新打开两项。接受的请求严格消费输入（nginx、HAProxy）；nginx 接受的结果由字节流唯一决定，N8u2 缩小为拒绝的结果、HTTP/0.9 与结果的存在。请求写出（MI-3）、跳过字节的读取语义（MI-4）与同一连接上的多个请求不在这一轮 | [`iv-v-a.md`](iv-v-a.md) |

<!-- entry roadmap-done 2040 -->
| 具体实现验证 IV-V-B（IV171–IV180、IV-F53、IV-F54，MI-3 S0） | 完成，状态 `CONDITIONAL`：nginx 写方的独立语义与 C 合同的连接，W1 以发送过程的前提为条件；机器证明、人工审查与可信前提分开。发送过程的 C 证明（S1）、声明长度（W2）、内容对应（W3）与 HAProxy 写方没有启动 | [`iv-v-b.md`](iv-v-b.md) |

<!-- entry roadmap-done 2045 -->
| 具体实现验证 IV-VI-A（IV181–IV190） | 完成：单请求消息符合 HF。nginx 的定理以单次调用的合同为条件；HAProxy 的另以头部阶段的读法 `HeadRead` 为条件；映射、见证、反例与独立性检查。标签机满足 `HeadRead` 当时是开放义务 IV-O190-1，由 IV-VII-A 给出 | [`iv-vi-a.md`](iv-vi-a.md) |

<!-- entry roadmap-done 2046 -->
| 具体实现验证 IV-VI-B（IV191–IV200） | 完成：请求处理与连接生命周期。事件审计、归属与守恒、到 HS 与 `SFDiscard` 的条件性对应、见证。跳过字节的读取（MI-4）、响应与关闭在现有语义中无法表达，登记为 UNSUPPORTED，没有添加事件。S1、第三方实现与 IV-O190-1 暂缓 | [`iv-vi-b.md`](iv-vi-b.md) |

<!-- entry roadmap-done 2047 -->
| 具体实现验证 IV-VI-C（IV201–IV210） | 完成：连接复用的审计，两个请求的条件性定理与见证。复用本身没有合同，缺失内容按函数列出，登记为开放义务 IV-O204-1（nginx）、IV-O205-1（HAProxy，IV-VII-A 已缩小）；`Spec.persistent` 已有的范围与向 HF 提出的增量需求另列 | [`iv-vi-c.md`](iv-vi-c.md) |

<!-- entry roadmap-done 2048 -->
| 具体实现验证 IV-VI-D1（IV211–IV220） | 完成：缩小 IV-O204-1。非零缓冲区偏移与 `headers_in.server` 的初值不再是前提；其余五个字段的初值（已由 IV-VI-D2 给出）、缓冲区交接与保持连接的路径当时缺合同，成本估计见报告 | [`iv-vi-d1.md`](iv-vi-d1.md) |

<!-- entry roadmap-done 2049 -->
| 具体实现验证 IV-VI-D3（IV231–IV240） | 完成：`ngx_http_set_keepalive` 在有剩余字节时，把这些字节与初始化好的新请求交给下一次解析，普通缓冲区与大缓冲区都已证明。正文剩余字节由 IV-VI-D4 继续；决定保持连接的路径与事件循环仍是前提 | [`iv-vi-d3.md`](iv-vi-d3.md) |

<!-- entry roadmap-done 2050 -->
| 具体实现验证 IV-VI-D4（IV241–IV250） | 完成：正文在 `header_in` 中时，由正文丢弃函数推出消费位置与剩余字节；正文在独立缓冲区中时，证明复制与交接保持正文读取器给出的剩余字节。两类路径上 `Left` 都是推导结论。IV-O204-1 剩余：解析入口与出口的组合（IV-VI-D5）、双请求的汇总定理（IV-VI-D6）、分块过滤器的连接、决定保持连接的路径、事件循环 | [`iv-vi-d4.md`](iv-vi-d4.md) |

<!-- entry roadmap-done 2051 -->
| 具体实现验证 IV-VI-D5（IV251–IV260） | 完成：在一个普通缓冲区场景中，把请求行入口、头部出口、正文结束、保持连接与下一请求入口接起来，两个请求的定理不再以 `NgxBody.InPlace` 为前提。IV-O204-1 剩余：同一块内存的对应、双请求的汇总定理（IV-VI-D6）、分块过滤器、决定保持连接的路径、事件循环 | [`iv-vi-d5.md`](iv-vi-d5.md) |

<!-- entry roadmap-done 2052 -->
| 具体实现验证 IV-VI-D6（IV261–IV270） | 完成：nginx 双请求主定理对每个给定的执行成立，有两个完整请求的见证；可信前提冻结，IV-O204-1 剩余的内容就是这份清单，不再另外安排证明。下一步是 IV-VI-E，把现有证据对应到 HF 的连接级义务 | [`iv-vi-d.md`](iv-vi-d.md) |

<!-- entry roadmap-done 2053 -->
| 具体实现验证 IV-VI-E（IV271–IV280） | 完成：nginx 的双请求执行对应到 HF 服务器的运行，并给出一条已知偏差的见证。下一步 IV-VI-F：把 HS 的请求方向结论转移到这些执行 | [`iv-vi-e.md`](iv-vi-e.md) |

<!-- entry roadmap-done 2054 -->
| 具体实现验证 IV-VI-F（IV281–IV290） | 完成：HS 的请求方向安全性质转移到 nginx 的双请求执行，结论写在由实现构造的观察上。IV-VI 在此闭合，下一阶段是 IV-VII（HAProxy） | [`iv-vi-f.md`](iv-vi-f.md) |

<!-- entry roadmap-done 2055 -->
| 具体实现验证 IV-VII-A、IV-VII-B（IV291–IV310） | 完成：HAProxy 的粗粒度头部读法义务 IV-O190-1 关闭，归入 H8k1、H8f 与跨构建对接；连接复用不再是独立前提，IV-O205-1 由更小的 IV-O300-1 取代；同一连接上任意多个请求的内容、消费位置与连续性；继续读取的必要条件（IV-O300-2），其中请求标志部分以历史存在为条件（IV-O310-1，已由 IV-VII-C 关闭）；HAProxy 到 nginx 组合缺少的环节。建议下一步 IV-VII-C：对应到 HF 的连接运行 | [`iv-vii-a.md`](iv-vii-a.md) |

<!-- entry roadmap-done 2056 -->
| 具体实现验证 IV-VII-C（IV311–IV330） | 完成：HAProxy 的连接复用自行推出 HF 的持久连接条件；任意请求序列对应 HF 的服务器运行；IV-O310-1 在 `ConnM` 上关闭；代理角色的适用范围；三个请求的见证；与 nginx 的对照。下一步：构造 HAProxy 的观察，把 HS 的安全性质迁移过来 | [`iv-vii-c.md`](iv-vii-c.md) |

<!-- entry roadmap-done 2057 -->
| 具体实现验证 IV-VII-D（IV331–IV350） | 完成：HS 的请求方向安全性质转移到 HAProxy 的任意请求序列；与实现无关的客户端与联合运行接口，兼容 FIN 条件；不经过 HF 的直接证明，它不需要连接模式的证据；与 nginx 的汇总。下一步 IV-VII-FINAL | [`iv-vii-d.md`](iv-vii-d.md) |

<!-- entry roadmap-done 2058 -->
| 具体实现验证 IV-VII-FINAL（IV351–IV362） | 完成：IV-VII 在此闭合。冻结 HAProxy 的核心定理、执行域、可信前提与跨构建依赖；与 nginx 的范围对照；HS 可复用的证据与可以交给 SD-II 的事件；HAProxy 到 nginx 组合的最小语义与工作量评估。下一阶段（IV-VIII）待用户决定 | [`iv-vii-final.md`](iv-vii-final.md) |

<!-- entry roadmap-done 2059 -->
| 具体实现验证 IV-VIII-A（IV363–IV382） | 完成：最小 HTX 表示，HAProxy 的转发决定 D 与写出 W 的函数模型，输出的合法性、对应与前缀性质，三个完整见证，新增可信前提 IV-O380 到 IV-O383d，第一阶段关口评估已通过，进入 IV-VIII-B | [`iv-viii-a.md`](iv-viii-a.md) |

<!-- entry roadmap-done 2059 -->
| 具体实现验证 IV-VIII-B1（IV383–IV394） | 完成：nginx 双请求定理对 `ser` 的依赖清点与推广，HAProxy 输出到 nginx 输入的接口定理与非空见证。后端连接上的排列见 IV-VIII-B2 | [`iv-viii-b1.md`](iv-viii-b1.md) |

<!-- entry roadmap-done 2059 -->
| 具体实现验证 IV-VIII-B2（IV395–IV412） | 完成：后端连接的函数模型，排列 R 的定理，来源对应，结束方式，三个运行见证，新增可信前提 IV-O387 到 IV-O389，组合前验收。与 nginx 的组合见 IV-VIII-C | [`iv-viii-b2.md`](iv-viii-b2.md) |

<!-- entry roadmap-done 2059 -->
| 具体实现验证 IV-VIII-C（IV413–IV442） | 完成：双请求跨实现对应，内容、边界、来源三组定理，两跳边界安全并列，接收覆盖条件消去，来源绑定 IV-O390 细化为五条调度规则，两个完整见证。已裁决进入，见 IV-IX-A | [`iv-viii-c.md`](iv-viii-c.md) |

<!-- entry roadmap-done 2060 -->
| 具体实现验证 IV-IX-A（IV443–IV456） | 完成：nginx 到 HF 的路线推广到任意合法文本，HAProxy 输出的持久条件由连接复用推出，第二跳的 HF 连接运行，两跳并列，两个完整见证。下一步 IV-IX-B | [`iv-ix-a.md`](iv-ix-a.md) |

<!-- entry roadmap-done 2061 -->
| 具体实现验证 IV-IX-B（IV457–IV486） | 完成：HF 代理转发请求的 18 项义务逐项核对，给出 `FwdReq` 剩余条件的充要形式、差异的反例、接到两跳运行的结论与见证，三个问题交还 HF。裁决为请求方向阶段闭合 | [`iv-ix-b.md`](iv-ix-b.md) |

<!-- entry roadmap-done 2062 -->
| 具体实现验证 IV-IX-FINAL（IV487–IV500） | 完成：HAProxy 到 nginx 请求方向的冻结与闭合。`HapToNgxFinal.request_direction` 把各项结论合成对同一组请求的一条陈述；总报告列出引用接口、18 项义务的分类、可信前提、对 HF、HS、SD-II 的移交与响应方向的重启条件。IV 的主动扩展随后暂停，响应方向以后独立立项 | [`iv-ix-final.md`](iv-ix-final.md) |

<!-- entry roadmap-done 2062 -->
| 具体实现验证 IV-X-A（IV501–IV530） | 完成：从 HAProxy 自身的执行记录构造 SD-II 的转发记录，证明 `FwdC` 的前三项，与 IV-IX-FINAL 的同一次执行对接，给出 `Known2` 与 `HCC2` 的剩余条件，划分 IV-O390 各条规则的责任。是否进入逐跳 `HCCI` 的对应（IV-X-B）与是否建立最小响应归属模型待裁决 | [`iv-x-a.md`](iv-x-a.md) |

<!-- entry roadmap-done 2062 -->
| 具体实现验证 IV-X-B（IV531–IV560） | 完成：现有 `HCCI`、`HCC2` 的请求投影；从 HAProxy 与 nginx 的执行构造读取记录；两跳请求一致性与转发一致性在同一次执行上合成；对接 SD-II-R-III；审查 `FwdCorr` 的粒度。登记两个证据缺口 IV-O391、IV-O392（未完成的读取）。请求方向闭合，响应归属与回传（IV-X-C）已批准 | [`iv-x-b.md`](iv-x-b.md) |

<!-- entry roadmap-done 2062 -->
| 具体实现验证 IV-X-C1（IV561–IV590） | 完成：从 HAProxy 的流与通道状态推出响应归属与回传，对任意有限个请求证明回传沿转发关系；相同内容响应的见证；每条复用规则的反例；在服务器与客户端接口之下合成 `HCC2`，并适配 SD-II-R-IV | [`iv-x-c1.md`](iv-x-c1.md) |

<!-- entry roadmap-done 2062 -->

| 具体实现验证 IV-X-C2（IV591–IV610、IV621–IV629） | 完成：由 nginx 的请求对象与写出事件推出响应按序对应请求，取代服务器接口 IV-O397a、IV-O397b；HAProxy 响应输出的函数模型；从 nginx 生成的响应到 RFC 客户端读回的状态码、正文与字段；内容相同与不同的见证。HCC v1 的对接见 IV-X-C2 之二 | [`iv-x-c2.md`](iv-x-c2.md) |

<!-- entry roadmap-done 2063 -->
| 具体实现验证 IV-X-C2 之二（IV611–IV620、IV629–IV630） | 完成：四份请求视图与四份响应视图各由本组件的记录得到；HCC v1 的良构、一致、完整与四个判定；关闭决定约束客户端的后续读取；`Safe` 与 `Gap` 的见证；覆盖表与最终关口（有条件的成功） | [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md) |

<!-- entry roadmap-done 2064 -->
| 具体实现验证 IV-X-C3（IV631–IV660） | 完成：nginx 与 HAProxy 的连接控制状态；宣布关闭的响应是最后一个；HCC v1 的判定去掉前提 IV-O404；第一个响应保持而第二个关闭、两跳决定不同、只到达一个响应、保留未读请求的见证；六个去掉规则的反例 | [`iv-x-c3.md`](iv-x-c3.md) |

<!-- entry roadmap-done 2065 -->
| 具体实现验证 IV-X-D1（IV661–IV690） | 完成：nginx 的请求与响应归入同一次执行；HAProxy 的指针模型与编号的补全；HCC v1 的判定去掉前提 IV-O390、IV-O393、IV-O401b；地址重用的反例；HEAD 与 POST 的双向见证 | [`iv-x-d1.md`](iv-x-d1.md) |

<!-- entry roadmap-done 2066 -->
| 具体实现验证 IV-X-D2（IV691–IV720） | 完成：两个程序在请求中途的读取位置；`IpOK` 与 `Fits` 由执行推出；HCC v1 的判定去掉前提 IV-O391、IV-O392；编号选择不影响判定；两侧各停在请求中途的二十种状态的见证。提前响应与 1xx（IV-X-D3）尚未开始 | [`iv-x-d2.md`](iv-x-d2.md) |

<!-- entry roadmap-done 2067 -->
| 具体实现验证 IV-X-D3-A（IV721–IV740） | 完成：上游生成并由 HAProxy 回传的 `100 Continue`；每个请求多个响应事件、一个最终响应；HCC v1 直接承接；两个相同请求、四个响应事件的见证。混合响应来源与 `Expect` 转换两项需求已提交 SD-II。定长请求的流式转发见 IV-X-D3-B1 | [`iv-x-d3a.md`](iv-x-d3a.md) |

<!-- entry roadmap-done 2068 -->
| 具体实现验证 IV-X-D3-B1（IV741–IV770） | 完成，结果 A：定长请求的流式转发，写出内容的来源、前缀与次序，请求到齐后与整体缓冲后转发的执行对应，等待 100 的客户端的见证。请求未到齐时的 HCC 观察（IV-O415）尚未完成；nginx 在正文后到的请求之后继续使用连接（IV-O416）由 IV-X-D3-B1-R 处理；客户端的接收进度（IV-O417）暂缓。提前的最终响应（IV-X-D3-B2）尚未开始 | [`iv-x-d3b1.md`](iv-x-d3b1.md) |

<!-- entry roadmap-done 2069 -->
| 具体实现验证 IV-X-D3-B1-R（IV771–IV800） | 完成，结果 A：正文晚到后的 nginx 连接复用，请求边界与剩余字节的交接，两个请求各自等待 100 的见证。IV-O416 在定长请求的执行域内解决。请求未到齐时的 HCC 观察（IV-O415）与客户端的接收进度（IV-O417）不变。提前的最终响应由 IV-X-D3-B2-A 处理 | [`iv-x-d3b1r.md`](iv-x-d3b1r.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-X-D3-B2-A（IV801–IV830） | 完成，结果 C，两个子域达到 A：nginx 提前最终响应的归属、剩余正文的去向与连接复用的条件，限于定长请求。请求未写完时的安全观察（IV-O415a）属于安全定义的表达能力，转交 SD-II；跨程序归属（IV-O415b）由 IV-X-D3-B2-B 处理。HAProxy 自行生成的最终响应不在内 | [`iv-x-d3b2a.md`](iv-x-d3b2a.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-X-D3-B2-B（IV831–IV860） | 完成，结果 C，其中归属证明与两类具体观察达到 A：未完成请求的端到端归属（IV-O415b），正文字节的生命周期，完整的联合执行，以及它在 HCC-X v0.1 中的判定。提前响应之后关闭连接的执行不能判为 `Safe`，这属于定义的完成性要求，交给 SD-II（IV-O415a） | [`iv-x-d3b2b.md`](iv-x-d3b2b.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-X-D3-B2-C（IV861–IV890） | 完成，结果 A：HAProxy 到 nginx 一跳上，任意执行都不是 HCC-X v0.1 的 `Viol`，已完成的状态都是 `Safe`，请求个数不限。完整两跳由 IV-X-E1 处理 | [`iv-x-d3b2c.md`](iv-x-d3b2c.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-X-E1（IV891–IV920） | 完成，结果 A：完整两跳的转发一致性，任意执行都不是 HCC-X v0.1 的 `TViol`，已完成的状态都是 `TSafe`，请求个数不限。客户端的独立接收与解析（IV-O417a）关闭，IV-O417b、IV-O417c 仍开放。没有处理活性、分块正文与 HAProxy 自己生成的响应 | [`iv-x-e1.md`](iv-x-e1.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-X-FINAL（IV921–IV930） | 完成，已总验收：IV-X 闭合，最终定理冻结，IV 全线暂停主动扩展。总报告汇总主定理、可信前提、C 合同与源码阅读的界线、见证、开放义务与重启条件 | [`iv-x-final.md`](iv-x-final.md) |

<!-- entry roadmap-done 2070 -->
| 具体实现验证 IV-XI（IV931–IV940） | 完成。用户裁决：技术上记为 A（限静止状态），处置按 B：在静止状态上，执行覆盖、观察相等与协议安全定理的复用都已证明；单个实例没有净节省。不自动追加阶段 | [`iv-xi.md`](iv-xi.md) |
| 具体实现验证 IV-XII-A（IV941–IV950） | 完成，结果 B：两条连接双向、非静止的执行对应沿运行有条件地延伸，身份保持，最终响应的来源有见证；联合的先后与三种 HF-X 没有事件的延伸仍是缺口 | [`iv-xii-a.md`](iv-xii-a.md) |
| 具体实现验证 IV-XII-B（IV951–IV960） | 完成，结果 B：响应读取进度与关闭的三个时刻，与原模型的投影两个方向都成立；1xx 与最终响应在给定历史中的来源（IV-O428、IV-O430 解决）；两个程序实际移动的见证。发送与关闭的延伸由 IV-XII-C 承接 | [`iv-xii-b.md`](iv-xii-b.md) |
| 具体实现验证 IV-XII-C（IV961–IV970） | 完成，结果 B：给定历史的联合执行，覆盖、持续延伸、跨跳先后与实际发送（IV-O425、IV-O431 在域内解决）；新步骤已在目标版本源码上人工核实。响应流式转发由 IV-XII-D 承接 | [`iv-xii-c.md`](iv-xii-c.md) |
| 具体实现验证 IV-XII-D（IV971–IV980） | 完成，结果 C：流式转发的模型、可达状态上的字节来源、末尾与中止（IV-O433 在函数模型上解决）；正在转发的响应不能进入现有 HF-X 执行，响应增量生成语义（IV-O437）由 HF 承接，对应证明由 IV-XII-E 承接。关闭定界响应没有组合见证（IV-O438，暂缓） | [`iv-xii-d.md`](iv-xii-d.md) |
| 具体实现验证 IV-XII-E（IV981–IV990） | 完成，结果 B：流式执行历史的联合执行，含未完成的响应，随历史延长；给定历史上的唯一生成步骤与决定时刻（IV-O437 在当前执行域内关闭）。HAProxy 转发时的定界决定只在历史中（IV-O439，由 IV-XII-F 解决） | [`iv-xii-e.md`](iv-xii-e.md) |
| 具体实现验证 IV-XII-F（IV991–IV1000） | 完成，结果 A，IV-XII 整体闭合：SD 2.0 所需事实的独立提取、选择独立性与时间保持；定长响应的强承诺由实现历史推出（IV-O439 在当前域内解决）。具体实现没有失步（`TRUnits.Desync_u`）尚未证明（IV-O440），由 IV-XIII-A 按 `TRHistMade.five_enough_u` 承接 | [`iv-xii-f.md`](iv-xii-f.md) |
| 具体实现验证 IV-XIII（IV1001–IV1015） | 完成，结果 A，正式闭合：限定执行域内 HAProxy + nginx 的函数模型没有 SD 2.0 失步（M1），总定理冻结。IV-F24、IV-F25 与 IV-O440 的安全方向关闭；`nine_facts` 的双向等价暂缓。非阻塞改进：IV-F26（三类部分读取缺具体见证）、IV-F27（已写明）。模型与源码的对应（M2）只有部分基础，部署结论（M3）没有完成 | [`iv-xiii-a.md`](iv-xiii-a.md)、[`iv-xiii-final.md`](iv-xiii-final.md) |
| 具体实现验证 IV-XIV（IV1016 起） | 进行中，目标：扩大 HAProxy + nginx 的执行域，最终覆盖默认配置下所有可达的 HTTP 协议版本、协议转换及通信行为。HTTP/1.1 是首个实施阶段。当前只证明了 HTTP/1.1 的一个子域。第一阶段 IV-XIV-A（IV1016–IV1025，覆盖审计）已完成，五项建议已获批准；`Laid` 的 18 个条款在扩大执行域之后是否适用，逐条见 IV1026。第二阶段 IV-XIV-B（IV1027–IV1042，客户端发送任意字节，HAProxy 接受或拒绝）已闭合，评审为 A。第三阶段 IV-XIV-D 进行中，分为未知总长的请求（D1，IV1043–IV1052，已闭合，评审为 A）、分块消息（D2，其中 D2-A，IV1053–IV1062，单个分块请求的转发与读取，已闭合，评审为 A，限定于它的实现对应目标；D2-B，IV1063–IV1072，它的响应与后面的任意有限个请求，已闭合，评审为 A，限定当前执行域；D2-B2，IV1073–IV1084，分块正文内部的读取进度、客户端分块输入的对应，以及连续请求、流式响应与拒绝的统一，已闭合，评审为 A，IV-O450 已关闭；D2-C1，IV1085–IV1095，客户端实际接收与连接生命周期，已闭合，评审为 A；D2-C2，IV1096–IV1105，完整读取的登记、响应方向的分块与代理自产响应，已完成，评审为 B+，IV-O462、IV-O464 已关闭；其后 P0 为 IV-O463 与 SD 2.1 的 `Registers`，P1 为 IV-O459）、HTTP/1.0（D3）。IV-XIII 的定理作为基线保持冻结。nginx + nginx 的差分建模由 DELTA 推进，安全证明排在其后，准备材料留存 | [`iv-xiv-a.md`](iv-xiv-a.md)、[`iv-xiv-b.md`](iv-xiv-b.md)、[`iv-xiv-d1.md`](iv-xiv-d1.md)、[`iv-xiv-d2.md`](iv-xiv-d2.md)、[`iv-xiv-d2b.md`](iv-xiv-d2b.md)、[`iv-xiv-d2b2.md`](iv-xiv-d2b2.md)、[`iv-xiv-d2c1.md`](iv-xiv-d2c1.md)、[`iv-xiv-d2c2.md`](iv-xiv-d2c2.md)、[`iv-xiii-final.md`](iv-xiii-final.md)、[`iv-pair-reuse.md`](iv-pair-reuse.md) |
| 实现差分语义库 DELTA-IV-C（选题 B，HAProxy 接 nginx） | 用户裁决 A−：HAProxy 模型迁移到 SD 2.1。后端连接的五项义务与可达性由模型推出；整条链路只可能在客户端的响应边界上失步；IV-F43 按 SD 2.1 分成“消息边界失步”与“事务归属正确”两个结论。同批完成 IV-O463、IV-O459（IV1106–IV1111）。多个客户端共享上游连接由 DELTA-V 承接 | `implementations/hapconn/`、[`delta-iv-c.md`](delta-iv-c.md) |

<!-- entry roadmap-done 2048 -->
| 具体实现验证 IV-VI-D2（IV221–IV230） | 完成：五个字段与解析状态的初值由 `ngx_http_create_request` 的 C 证明给出，前提是最小的分配合同。缓冲区交接已由 IV-VI-D3 给出 | [`iv-vi-d2.md`](iv-vi-d2.md) |

<!-- entry roadmap-coverage 2580 -->
| 具体实现验证 IV-II 至 IV-V | IV-II：nginx 的 N5–N7、N8h、N8o5、N8u2、N8u3、N13（nginx 已阶段性闭合，按需要重新打开），N8f 剩余的 N8f3、N8f4，N8d 剩余的 N8d3、N8d5、N8t2，N8i 剩余的 N8i3、N8i4，N8j 剩余的 N8j2，N8k 剩余的 N8k2、N8k3；IV-III：HAProxy 的 H5–H7、H8f、H8h1、H8j、H8k1、H8k2、H8k4–H8k6、H8k8、H12（HAProxy 已阶段性闭合，按需要重新打开）；IV-IV：接口审计已完成；C 程序层的组合与性质传递（模型层已由 IV-I 完成），以及跨构建边界 N8k4、N8i5、N8j3、N8d4、N8f5，按需要重新打开；IV-V：Node.js/llhttp、Go net/http | [`iv-v1.md`](iv-v1.md)、[`iv-v2.md`](iv-v2.md)、[`iv-v3.md`](iv-v3.md)、[`iv-v4.md`](iv-v4.md)、[`iv-v5.md`](iv-v5.md)、[`iv-v6.md`](iv-v6.md)、[`iv-v7.md`](iv-v7.md)、[`iv-v8.md`](iv-v8.md)、[`iv-v9.md`](iv-v9.md)、[`iv-final.md`](iv-final.md)、[`iv-hap-v1.md`](iv-hap-v1.md)、[`iv-hap-v3.md`](iv-hap-v3.md)、[`iv-hap-v4.md`](iv-hap-v4.md)、[`iv-hap-v5.md`](iv-hap-v5.md)、[`iv-hap-final.md`](iv-hap-final.md)、[`iv-iv.md`](iv-iv.md) |

<!-- entry limitations-scope 3300 -->
| 具体实现验证 IV-I | 结论的对象是实现侧模型 `IStep`、`IStepH`，C 源码到这两个模型仍是人工审查或开放义务（nginx：N5–N7、N8h–N8j、N8o5、N13；HAProxy：H5–H7、H8f、H8h1、H8h3、H8j、H8k 各行、H12）；域是 nginx 的 `Env` 与 HAProxy 的 `IGave`；只看请求方向；PES 读法已退役 | [`iv-v1.md`](iv-v1.md) |

<!-- entry limitations-scope 3310 -->
| 具体实现验证 IV-II-A | 机器证明只覆盖 `ngx_http_handler` 从入口到调用 `ngx_http_core_run_phases` 的一段，配置与结构体布局固定（arm64 LP64，含 gzip，不含 SSL、HTTP/2、HTTP/3），请求不是内部请求；`ngx_http_process_request`、`ngx_http_read_early_body` 不改动相关字段是人工审查（N8k2）；之后只清零、不再置一是赋值表加审查（N8k3），提前关闭何时发生不作证明 | [`iv-v2.md`](iv-v2.md) |

<!-- entry limitations-scope 3320 -->
| 具体实现验证 IV-II-B1 | 头部处理合同是条件性的：运行时散列表由静态表建成（N8i3）、处理循环与状态表示（N8i4）是人工审查；其余处理函数按 VST 合同读出，不是 Clight 执行上的证明（N8h）。用到一体化构建与 dune 构建两边定理的 PES 结论，没有由同一个内核检查（N8k4、N8i5）。单次调用不改动其他字段与元素内容由 IV-II-C1 证明（N8i6） | [`iv-v3.md`](iv-v3.md)、[`iv-v4.md`](iv-v4.md) |

<!-- entry limitations-scope 3330 -->
| 具体实现验证 IV-II-B2 | target 合同只对请求行解析成功（`NGX_OK`）的行成立；asterisk 形式被解析器拒绝，CONNECT 的 authority 不会出现在被接受的请求中。nginx 没有保存原始 target 的字段，它是由指针与输入历史定义的幽灵观察。解析函数的合同按 VST 部分正确性读出（N8h）；指针在使用之前不变、单次调用与调用循环的合同如何拼接是人工审查（N8j2）；代入 `nh_pes_t` 跨越两个 Rocq 构建（N8j3） | [`iv-v4.md`](iv-v4.md) |

<!-- entry limitations-scope 3340 -->
| 具体实现验证 IV-II-B3 | Host 合同不说明两种由环境决定的结局：小写副本分配不到内存、选不出虚拟服务器（N8d3）。选中哪个虚拟服务器、使用哪份配置没有建模；有效的服务器名不是 Profile v3 的单独观察，它与转发时写出的 Host 的关系没有结论。`ngx_http_process_host` 的证明针对一份 C 副本，三处写法差异由脚本还原后与源码逐词比较，结构体声明不在比较范围内；合同按部分正确性读出（N8h）；代入 `nh_pes_s` 跨越两个 Rocq 构建（N8d4） | [`iv-v5.md`](iv-v5.md) |

<!-- entry limitations-scope 3350 -->
| 具体实现验证 IV-II-B4 | `process_request_header` 的合同不说明选不出虚拟服务器的请求，也不说明打开 `allow_connect` 之后的 CONNECT 请求（N8f3）；这次调用紧跟在最后一行之后，靠读源码（N8f4）。`headers_in.server` 与 `port` 最终保存参考读者选出的名字，这一点没有证明（N8d5）。五个局部关系各自非空，不等于一次完整执行同时给出五个回答；同一份状态上的组合见 IV-II-C1。合同按部分正确性读出（N8h）；代入 `nh_pes_p` 跨越两个 Rocq 构建（N8f5） | [`iv-v6.md`](iv-v6.md) |

<!-- entry limitations-scope 3360 -->
| 具体实现验证 IV-II-C1 | 联合存在性说的是合同允许的调用能够首尾相接，不是 nginx 的一次真实执行。请求创建时的初值、每一行至多调用一次、两次调用之间不写共享字段、`ngx_http_process_request` 与 `ngx_http_read_early_body` 不写相关字段，靠读源码（N8i4、N8f4、N8j2、N8k2）。请求行的交接定理针对一次解析调用读完的行。处理函数单元与其他单元的结构体按字段名对应，不是同一个布局。拒绝之后的内存没有描述。不证明通用的内存安全、并发安全与终止性 | [`iv-v7.md`](iv-v7.md) |

<!-- entry limitations-scope 3370 -->
| 具体实现验证 IV-II-C2-A | 独立语义描述一个请求，不描述一条连接上的多个请求。提前结束（长度上限、超时、内存不足、后续清零）、正文解析失败、等待更多字节的流都没有对应的结局。服务器名的长度是自由的，关于服务器名与虚拟服务器选择没有结论（N8t2、N8d5）。头部处理函数的拒绝是过近似：只要求在已保存的某个前缀上拒绝。与连接模型的比较只在默认配置下成立；从字节流开始的比较只覆盖结局 `RsAcc`，不含 HTTP/0.9 与拒绝。结局与观察是 nginx 自己的，不是 HTTP 观察的通用语言。独立不等于更强：合同按部分正确性读出（N8h），调用者的顺序仍靠读源码 | [`iv-v8.md`](iv-v8.md) |

<!-- entry limitations-scope 3380 -->
| 具体实现验证 IV-II-C2-B | 精化是条件性的：调用者已经正常完成或拒绝，不是没有结局的结束，也不是格式错误的 chunked 正文；请求从缓冲区起点开始，不含流水线中的后续请求。没有证明任意字节流都有这样的运行，也没有证明两次运行的结局相同（N8u2；两次都接受时已由 IV-V-A 证明）。程序侧只覆盖请求行与头部循环，以 VST 合同为条件（N8h），处理函数的回答是前提；要求 `allow_underscores` 关闭、`ignore_invalid_headers` 打开。两个合同之间的连接、读取期间不写共享字段、头部循环之后的调用顺序仍靠读源码（N8i4、N8f4、N8j2、N8k2、N8o5） | [`iv-v9.md`](iv-v9.md) |

<!-- entry limitations-scope 3390 -->
| 具体实现验证 IV-II-FINAL | 不是任意真实执行的完整覆盖，也不是二进制符合性。`ngx_http_process_request_uri`、`ngx_http_set_virtual_server` 的错误与头部循环之后的其他结束只有记录，没有描述，其中可能有对请求的拒绝（N8u3）。头部循环恰好在处理函数拒绝时结束，是前提（N8i4）。组合定理只到头部循环结束，被接受的请求还要加上之后的调用顺序（N8f4、N8k2、N8o5） | [`iv-final.md`](iv-final.md) |

<!-- entry limitations-scope 3400 -->
| 具体实现验证 IV-III-A | HAProxy 的语义以头部阶段与 trailer 阶段为参数；C 函数的标签机怎样满足它们的条件见 IV-III-B1。`h1_headers_to_hdr_list` 的证明以五个被调函数的合同为前提（H8k1），不含函数入口（H8k2）。正文阶段的 C 证明见 IV-III-B2，调用循环靠阅读（H8j、H8k4）。只比较结束的运行，不声称任意输入都有运行 | [`iv-hap-v1.md`](iv-hap-v1.md) |

<!-- entry limitations-scope 3410 -->
| 具体实现验证 IV-III-B1 | 标签机满足 `StagesOk` 的定理以三条关于字段值解析函数的性质为前提，它们从 C 代码读出，没有证明（H8k1）。C 的证明只覆盖头部的首次调用；等待之后的续读见 IV-III-C1（H8k5）。trailer 的结尾（H8k2）、头部之后的检查（H8f）靠阅读。正文出错的位置见 IV-III-B2（H8k6）。`mach_total` 说的是标签机有结果，不是 C 函数终止 | [`iv-hap-v2.md`](iv-hap-v2.md) |

<!-- entry limitations-scope 3420 -->
| 具体实现验证 IV-III-B2 | 正文合同以六个被调函数的规范为前提（H8k8），其中连续 chunk 的快路径 `h1_parse_full_contig_chunks` 与 HTX 的写入没有证明。HTX 消息只以它携带的正文出现，不描述它的结构。一个没有结束的 size 行占满缓冲区时 C 报错，语义只是等待；出错的调用返回 0，HTX 里已经有什么不作承诺，事件中的正文只是模型的记账；出错的位置在公共合同中仍是过近似，不论哪条路径（H8k6）；`body_len` 只证到等于累计长度模 2^64。只覆盖请求的定长与 chunked 正文。`h1_parse_chunk` 去 goto 的改写靠差分测试。头部标签机的结论与正文合同在两次构建中检查。调用者怎样推进偏移、删除字节，靠阅读（H8j、H8k4） | [`iv-hap-v3.md`](iv-hap-v3.md) |

<!-- entry limitations-scope 3430 -->
| 具体实现验证 IV-III-C1 | 恢复调用的静默扫描与 `switch` 入口从 C 代码读出，没有证明（H8k5）；增量语义的定理说的是标签机。分段到达与一次到达只在等待前没有改写缓冲区、没有留下 Connection 标志时证明一致；一般情形下字段值可能不同，拒绝可能推迟，两者都有见证，差别的范围没有定理。Connection 解析的见证是手工转写，没有与 C 代码连接（H8k1）。返回时的字段内容只对请求的首次调用证明，不含 trailer（H8k2） | [`iv-hap-v4.md`](iv-hap-v4.md) |

<!-- entry limitations-scope 3440 -->
| 具体实现验证 IV-III-C2 | 调用者 `HapDemux.DStep` 从 C 代码读出，没有证明 C 的 `h1_process_demux` 就是它（H8k4）；快速转发、撤销头部段时保留的标志、正文调用前的内存、缓冲区已满时才放弃 size 行也是读出的。HTX 的空间不在状态中，因空间或 stream 而退出是非确定性的，可能多于真实程序；正常后继存在不排除它们。调用最多五步返回说的是这个语义，不是 C 函数终止；完整的请求内容只对完成的运行成立，其余结束只给出解析状态；请求是否读完取决于环境。字段过多与语法错误在 C 中合并，本轮都归入拒绝。出错时不承诺已交出的正文。VST 与标签机的结论在两次构建中检查，没有一条定理同时引用两者。不含 HTTP/2 升级、从 TCP 升级的连接、响应方向 | [`iv-hap-v5.md`](iv-hap-v5.md) |

<!-- entry limitations-scope 3450 -->
| 具体实现验证 IV-III-FINAL | 不是任意真实执行的完整覆盖，也不是二进制符合性。连接前提 H8k1、H8k2、H8k4–H8k6、H8k8、H8f、H8h1、H8h3 仍靠阅读。接口只说解析完成的请求，观察时点可以早于调用返回，也不涉及之后的转发：不能得出“每个输入都有结果”。有改写或撤销时，头部段不保证是原始字节，两次运行之间没有结论。标签机与 VST 的证明在两次构建中检查 | [`iv-hap-final.md`](iv-hap-final.md) |

<!-- entry limitations-scope 3460 -->
| 具体实现验证 IV-IV | 对照的是两份语义的接口，不是两个实现对同一请求的行为；没有“一个接受、另一个拒绝”的结论。nginx 的分段无关性只覆盖接受的带头部的请求（N8u2），HAProxy 的只覆盖没有改写的运行。两套 C 证明不能在一个内核中组合 | [`iv-iv.md`](iv-iv.md) |

<!-- entry limitations-scope 3470 -->
| 具体实现验证 IV-V-A | 只比较两次接受：一次接受、另一次拒绝或等待时没有结论；HTTP/0.9 的结果不带剩余字节，不在接口之内。结论关于实现语义，落到 C 程序仍以 N8h、H8k1、H8k4 等为条件。严格消费只说一个请求；下一个请求从剩余字节读起，两份语义都没有作为连接上的定理给出 | [`iv-v-a.md`](iv-v-a.md) |

<!-- entry limitations-scope 3480 -->
| 具体实现验证 IV-V-B | 组装成功不等于已经发送：连接上的分段以前提 MI3-P1 为条件，没有 C 证明。末尾可以有没写完的请求；同一个请求可以完整出现在两条连接上。声明长度与请求体是否一致不在结论之内（`SpecUpstream.length_free`）。只覆盖默认配置，请求体全部在内存，且数据从缓冲区的 `start` 开始 | [`iv-v-b.md`](iv-v-b.md) |

<!-- entry limitations-scope 3485 -->
| 具体实现验证 IV-VI-A | 方向是“HF 读出且实现接受，则两者对应”。不保证合法请求都被接受，也不保证接受的 HF 都读得出（`NgxHFWitness.accepts_more`；这不等于 RFC 不许可）。目标 URI 是用 HF 的函数从保存的内容重建的，不涉及 nginx 内部的规范化与路由。只说连接上的第一个请求，不涉及响应、转发、处理事件与连接保持。nginx 丢弃名字含其他字符的字段与 trailer。HAProxy 的定理以 `HeadRead` 为前提，没有对标签机或 C 代码证明（IV-O190-1），见证用的是参考头部阶段，且不含 chunked 与改写过的运行。落到 C 程序仍以 IV-II、IV-III 的连接前提为条件 | [`iv-vi-a.md`](iv-vi-a.md) |

<!-- entry limitations-scope 3486 -->
| 具体实现验证 IV-VI-B | 两份语义没有响应、应用处理完成、实现关闭连接与主动放弃字节的事件。`LifeHS` 中 `k_skip = 0`、`k_open = true` 是映射的结果，不说明实现没有丢弃字节或没有关闭（MI-4 仍为 UNSUPPORTED）。拒绝与中断的请求没有结束位置，其余字节的去向不明，不能归类为放弃（`LifeWit.refused_buffer`）。提交指读到请求末尾，不是应用已处理。只说连接上的首个请求，`ProcOrigin` 中区分不同提交的部分此时是空真的。HAProxy 到 HS 只有状态可达，不是逐步精化；写出与送达的事件是选择的环境。HAProxy 有改写时，删除的字节只有数量上的结论。HAProxy 与 HS 的客户端结论以 `HeadRead` 为前提（IV-O190-1），限于没有改写、没有 Transfer-Encoding 的运行 | [`iv-vi-b.md`](iv-vi-b.md) |

<!-- entry limitations-scope 3487 -->
| 具体实现验证 IV-VI-C | 不是关于真实连接执行两个请求的结论。`Reuse`、`HReuse` 是对复用合同的要求，nginx 与 HAProxy 是否满足在该轮没有证明（IV-O204-1、IV-O205-1；后者由 IV-VII-A 缩小为函数模型）。只说第一个请求正常完成的两个相继请求；不涉及响应、响应次序、何时必须关闭、出错之后的字节、超时与请求数上限。nginx 决定保持连接只是必要条件，HAProxy 的这个决定不在语义内。HAProxy 的结论另需 `HeadRead`，并限于没有改写、没有 Transfer-Encoding 的运行 | [`iv-vi-c.md`](iv-vi-c.md) |

<!-- entry limitations-scope 3488 -->
| 具体实现验证 IV-VI-D1 | 只谈后续请求的入口之后。`ReuseIn` 仍是没有完全证明的条件：第一个请求的剩余字节已在交接的缓冲区里、连接确实保持（IV-O204-1）；五个字段与解析状态是初值已由 IV-VI-D2 证明，`ngx_http_set_keepalive` 中的交接已由 IV-VI-D3 证明。与 VST 结论按陈述对接，不在同一个内核里组合；端到端的 `SemCaller.line_steps` 仍只从偏移 0 陈述 | [`iv-vi-d1.md`](iv-vi-d1.md) |

<!-- entry limitations-scope 3489 -->
| 具体实现验证 IV-VI-D2 | 部分正确性：只谈返回的调用。`InitRun.Unit`、分配器合同 `ReqMem.Alloc` 与 `CreateRun.Entry` 是前提，`ngx_palloc.c` 没有证明。限于默认配置与 `arm64-macosx`、LP64 的结构体布局。结论在函数返回的时刻成立；流水线请求的字段保持到 `ngx_http_set_keepalive` 返回，由 IV-VI-D3 证明，之后到解析器第一次读取之间不变仍是前提。C 单元、请求行单元与调用者语义按 `SpecRequestInit.new_request` 对接，不在同一个内核里组合；返回的内存满足 `InitRep`、`LineInit` 是前提 | [`iv-vi-d2.md`](iv-vi-d2.md) |

<!-- entry limitations-scope 3490 -->
| 具体实现验证 IV-VI-D3 | 部分正确性，只谈有剩余字节的调用。`Alloc`、`Callees`（三个外部函数的写入位置）与 `KeepEntry`（调用时的区域不相交、两条路径之一的条件）是前提。结论在 `ngx_http_set_keepalive` 返回的时刻成立，事件循环没有建模。经过 `ngx_http_close_connection` 的执行只知道该函数被调用并返回，不知道连接在操作系统中是否关闭。剩余字节在调用时已位于 `r->header_in` 是前提（`Left`），IV-VI-D4 在两类正文路径上给出；没有剩余字节的路径只审计。限于默认配置、kqueue 与 `arm64-macosx`、LP64。C 单元与调用者语义按 `SpecHandoff` 对接，不在同一个内核里组合 | [`iv-vi-d3.md`](iv-vi-d3.md) |

<!-- entry limitations-scope 3491 -->
| 具体实现验证 IV-VI-D4 | 部分正确性。只覆盖没有正文或完整的定长正文在缓冲区中被丢弃，以及 `ngx_http_copy_pipelined_header` 本身。由应用读取的缓冲区内正文、丢弃时超出缓冲区的正文只审计；分块过滤器与剩余字节的关系是前提。`BodyEnd.Held`（跨阶段的内存保持假设：到 `ngx_http_set_keepalive` 调用为止，`header_in`、`pos`、`last` 与未读字节满足 `Mem.unchanged_on`，中间控制路径未验证）、`memcpy` 的标准含义、`NgxBody.InPlace` 与 `NgxBody.Copied`（解析器或正文读取器的出口对应 C 内存）是前提。为新分配缓冲区的路径加强了 `Alloc.al_palloc` | [`iv-vi-d4.md`](iv-vi-d4.md) |

<!-- entry limitations-scope 3492 -->
| 具体实现验证 IV-VI-D5 | 部分正确性，只覆盖连接自己的缓冲区与已完整到达、由 `ngx_http_discard_request_body` 跳过的定长正文。各单元之间按记录对接：头部出口与正文函数入口、`ngx_http_set_keepalive` 返回与请求行循环入口（`AtEntry`）、请求行与头部两份结构体副本（`SameReq`）看到同一块内存，都是前提。`content_length_n` 等于解析出的长度（`NgxExit.ExitAt`）、位域取 0 或 1、容量上界也是前提。`BodyEnd.Held` 与控制路径没有变化。组合见证的 C 一侧是模型程序，请求行与头部的 VST 合同没有在它上面具体执行 | [`iv-vi-d5.md`](iv-vi-d5.md) |

<!-- entry limitations-scope 3493 -->
| 具体实现验证 IV-VI-D6 | 恰好两个都被接受的请求；第一个没有正文，或定长正文已全部在连接自己的缓冲区中并被丢弃函数跳过。执行在调用者语义中给定，不是一次给定的 C 执行；它与 C 记录相符（`NgxTwo.TwoRepr`）、`Held`、控制路径、外部函数合同与两套工具链之间的对接都是前提，完整清单见报告的 IV269。HS 从第一个结束状态走到第二个，另需第一个请求在正文入口后没有再读入字节。不涉及响应、关闭、拒绝与终止性 | [`iv-vi-d.md`](iv-vi-d.md) |

<!-- entry limitations-scope 3494 -->
| 具体实现验证 IV-VI-E | 只有请求方向，恰好两个被接受的请求，非代理，`Continuous` 的执行，并要求 `ReqPersists false q1`；nginx 的保持连接决定不能推出这个条件。HF 运行没有回答任何请求，不表示 nginx 的响应正确。响应、拒绝、关闭、代理、任意数量的请求与 `JRun` 未覆盖。IV-VI-D 冻结的可信前提全部适用 | [`iv-vi-e.md`](iv-vi-e.md) |

<!-- entry limitations-scope 3495 -->
| 具体实现验证 IV-VI-F | 客户端与 nginx 之间的一跳，请求方向，恰好两个被接受的请求，SD 1.0。nginx 读入了后续字节时，覆盖这些字节的合法客户端运行是前提，它可能不存在（`NgxTwoSafe.close_no_more`）。不经过 HF 的版本要求给定写方的文本划分，不是关于任意输入或任意客户端的结论。不涉及代理、转发后的请求、响应、多连接与 SD-II。IV-VI-D 冻结的可信前提全部适用，不是关于任意 C 执行的定理 | [`iv-vi-f.md`](iv-vi-f.md) |

<!-- entry limitations-scope 3496 -->
| 具体实现验证 IV-VII-A、IV-VII-B | HAProxy 作为前端读取请求；给定的执行中每个请求都已完成，没有就地改写，没有 Transfer-Encoding，方法不是 CONNECT。字段值函数与解析后检查的合同、分离与新建流的函数模型（IV-O300-1）、连接模式的函数模型（IV-O300-2）、调用者循环（H8k4）没有对 C 证明；标签机的定理代入上层定理是跨构建对接。本轮的定理没有宣称 `close` 的义务得到遵守，也没有给出 HF 连接运行，两者见 IV-VII-C。不涉及流处理、转发、后端连接与响应内容 | [`iv-vii-a.md`](iv-vii-a.md) |

<!-- entry limitations-scope 3497 -->
| 具体实现验证 IV-VII-C | IV-VII-A/B 的执行域与可信前提全部适用；另外连接模式的函数模型（IV-O300-2）成为主定理的前提，字段值函数的合同（H8k1）增加 `CONN_CLO`、`CONN_KAL` 两位。HF 的运行没有回答任何请求，不表示 HAProxy 的响应正确。请求限于 HTTP/1.1；HTTP/1.0 带 `keep-alive` 时，请求侧保持连接判定与 HF 的代理持久条件存在差异，实际连接复用尚未证明。结论的执行域是带模式更新证据的 `HapServer.ConnM`；`HapMany.Conn` 推出 `ConnM` 没有证明。不涉及转发、后端连接与 HS 安全性质的迁移 | [`iv-vii-c.md`](iv-vii-c.md) |

<!-- entry limitations-scope 3498 -->
| 具体实现验证 IV-VII-D | 客户端与 HAProxy 前端之间的一跳，请求方向，一条连接，给定的执行中每个请求都已完成，SD 1.0。剩余输入不是后续请求的开头时，覆盖它的合法客户端运行是前提；最后一个完成的请求说了 `close` 而仍有剩余输入时，这样的客户端不存在（`HapSafe.no_client`）。直接证明要求给定写方的文本划分，不是关于任意输入的结论。IV-VII-C 的执行域与可信前提适用；直接证明不需要其中的连接模式部分。不涉及响应、转发、后端连接、多连接与 SD-II | [`iv-vii-d.md`](iv-vii-d.md) |

<!-- entry limitations-scope 3499 -->
| 具体实现验证 IV-VII-FINAL | IV-VII 的全部执行域限制与可信前提集中在 IV352 与 IV353。标签机的 `HeadReads` 代入上层定理仍是跨构建对接。HAProxy 保存的请求到转发的请求、后端写出与后端连接上的排列都没有语义，所以两个实现各自的边界安全**不能**推出 HAProxy 到 nginx 的组合安全 | [`iv-vii-final.md`](iv-vii-final.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-VIII-A | D 与 W 是函数模型，与 C 代码的对应没有机器证明（IV-O381、IV-O382）；配置固定，“前端与后端之间不改写、不重复”是前提（IV-O383a 到 IV-O383d）；正文完整后才开始写出，流式转发没有建模（IV-O384）；absolute-form 没有建模（IV-O385）；标志字的含义是前提（IV-O380）。只有 HTTP/1.1、origin-form 或 `*` 目标、无正文或完整定长正文的单个请求。输出不能写成 `ser q'`，所以关于 `ser q` 的 nginx 定理不能直接引用（nginx 一侧已由 IV-VIII-B1 推广）。多次写出的排列与两个实现的组合仍没有证明。`Connection` 列出的字段被转发，对照 HF 的核对见 IV-IX-B | [`iv-viii-a.md`](iv-viii-a.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-VIII-B1 | 后端连接上的字节是 `o1 ++ o2 ++ …` 是前提（由 IV-VIII-B2 的模型给出，组合见 IV-VIII-C）；nginx 接受两个请求是前提；第一个请求的正文须在头部解析结束时已在缓冲区中；HAProxy 读取的客户端字节与 nginx 到 HF 服务器运行的路线仍以 `ser` 陈述。这不是 HAProxy 到 nginx 的端到端结论 | [`iv-viii-b1.md`](iv-viii-b1.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-VIII-B2 | 连接模型是读源码得到的函数模型（IV-O387）；连接池中的每个流都在 IV-VIII-A 的执行域内（IV-O388），排除健康检查复用连接池、HTTP/2 前端与协议升级；内核接受不等于服务器收到（IV-O389）。没有说每个请求都被发送或只发送一次；来源对应是逐项的，不含同一客户端连接、次序与不重复（IV-O390）；没有建模响应。与 nginx 的执行组合见 IV-VIII-C | [`iv-viii-b2.md`](iv-viii-b2.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-VIII-C | 流的调度（一个流对应一个读完的请求，至多附着一次，没有其他客户端使用这条后端连接）是前提，不是从代码证明的（IV-O390）；真实的共享连接池不满足它。只有请求方向、一条客户端连接、一条后端连接、nginx 接受的两个请求；没有说请求一定会被接受。字段的结论只涉及双方都保留的名称。两跳边界安全是并列的结论，不是完整的 HF 代理符合性，也不涉及 SD-II | [`iv-viii-c.md`](iv-viii-c.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-IX-A | 每一跳各有一条 HF 连接运行，不是一条 HF 代理运行：没有陈述转发时机、代理对字段的其他义务与响应。第一跳沿用 `HapSafe.hap_safe` 的条件；第二跳的条件与 IV-VIII-C 相同，包括流的调度规则（IV-O390）。输出持久的结论依赖连接模型对复用条件的转录（IV-O387） | [`iv-ix-a.md`](iv-ix-a.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-IX-B | 只核对请求方向，对象是没有配置规则的函数模型，不是真实部署。分块编码、trailer、absolute-form、协议升级不在执行域内，`fq_coding` 与 `fq_trailers` 因此是空真。`fq_via`、`fq_max`、`fq_hop`、`fq_host_gone` 不成立；`fq_loop` 需要部署信息。`fq_length` 的文本要求依赖 HAProxy 拒绝前导零的固定配置。响应方向与流式转发仍开放（IV-O386） | [`iv-ix-b.md`](iv-ix-b.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-A | 对象是 HAProxy 的函数模型，一条客户端连接与一条后端连接，请求方向。转发记录中的编号来自流的调度规则（IV-O390），来源覆盖依赖“没有其他来源的附着”，真实的共享连接池不满足它。只证明 `FwdC` 的前三项；第四项与 `Known2` 的响应部分没有模型，`HCC2` 没有证明。`fwdok` 取 `FwdCorr`，只比较 `HapForward.kept` 选出的字段，不表示代理符合 HF 的转发规则。引用的是 SD-II-R-II 的定义 | [`iv-x-a.md`](iv-x-a.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-B | 对象是函数模型，一条客户端连接与一条后端连接，请求方向，nginx 完成的读取限于两个。未完成的读取没有记录（IV-O391、IV-O392），只有条件性的结论。请求的一致性不等于 `HCC2`：响应的归属与转发没有模型，也不能给出 `RHop3` 的 `Safe3`。`HapReads.Held` 与 `FwdCorr` 只比较 `HapForward.kept` 选出的字段。编号层面的关联仍依赖 IV-O390 | [`iv-x-b.md`](iv-x-b.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-C1 | 对象是函数模型，一条客户端连接与一条后端连接，每个请求一个最终响应，没有临时响应、读到关闭为止的响应、重试与缓存。流与通道的指针关系来自源码阅读（IV-O393 到 IV-O395），没有 C 合同。响应来源依赖服务器接口 IV-O397a、IV-O397b，它们不含活性，客户端的取得依赖 IV-O398，两者都没有证明。HAProxy 写给客户端的响应只有来源、区间与通道记录的值，没有实际写出的字节（IV-O399a 到 IV-O399c）。没有从实现状态到 R-IV 固定请求视图的映射，不能声称 `RHop4.CSafe` | [`iv-x-c1.md`](iv-x-c1.md) |

<!-- entry limitations-scope 3500 -->

| 具体实现验证 IV-X-C2 | 限于两个请求与定长的单个最终响应。nginx 的响应控制与文本、HAProxy 的输出都是由源码阅读得到的函数模型（IV-O401、IV-O399a），没有 C 合同。nginx 核心不检查处理器是否生成了完整的响应，这是契约 IV-O400；正文结束前的回答在执行域之外（IV-O402）；正文经过 HAProxy 通道不变仍是前提（IV-O399b），内容保持的结论因此是条件性的；请求执行与响应控制是两套模型的条件性组合，没有逐步对应（IV-O401a 到 IV-O401c）；`NgxToClient.cl_places` 没有考虑关闭决定，考虑关闭的读取见 IV-X-C2 之二；网络按序传输是前提（IV-O403）。没有证明响应一定会生成，也没有证明内容对目标资源正确 | [`iv-x-c2.md`](iv-x-c2.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-C2 之二 | HCC v1 的 `Safe` 以 P1 至 P9 为条件，其中 HAProxy 的响应路径、nginx 的响应控制与文本是源码阅读得到的函数模型。宣布关闭的响应是连接上的最后一个是前提 IV-O404，它是良构的必要条件（`HccLife.hcc_needs`）；IV-X-C3 已由两个程序的控制状态推出它。两跳共用目标标识的环境参数是部署前提 IV-O405。请求的字段名限于字母、数字和“-”，不含 Connection、Upgrade、TE；`*` 在域外（`HccView.star_out`）。HAProxy 自己生成的响应没有视图，得到 `Gap`。HCC v1 不包含内容完整性，它的限制 R-V-17、R-V-18 原样继承 | [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-C3 | nginx 的 `r->keepalive`（IV-O406）与 HAProxy 的 `h1s->flags`（IV-O407）的取值规则由源码阅读得到，没有 C 合同；第三方 nginx 模块不在其中。没有 TCP 关闭的模型，也没有证明宣布关闭之后连接一定关闭，或宣布保持之后一定继续。HCC v1 的结束标志是响应方的决定，不是套接字的状态（`HccClose.closed_other`）。HAProxy 自己生成的响应写出什么 Connection 字段没有文本层的证明，只有控制状态上的次序。HEAD 的双向执行由 IV-X-D1 补上（`HccJointWit.head_both`）。IV-X-C2 之二的其他前提与限制不变 | [`iv-x-c3.md`](iv-x-c3.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D1 | 取代编号对应的三条步骤前提（IV-O408 流对象、IV-O409 响应通道、IV-O410 nginx 的当前请求对象）由源码阅读得到，没有 C 合同。地址只是名字，没有内存安全的结论；流只在没有指针引用时释放是前提，去掉它有反例（`HapPtr.stale`）。仍是单客户端连接、单后端连接、没有重试、nginx 恰好接受两个请求；没有连接池、子请求与内部重定向。IV-X-C3 的其他前提与限制不变 | [`iv-x-d1.md`](iv-x-d1.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D2 | 未完成的读取只在这些状态下有结论：HAProxy 与 nginx 都没有拒绝或截断当前请求，正文按长度读取，客户端的下一个请求不是 CONNECT 且没有 Transfer-Encoding。HAProxy 的部分头部依赖 IV-O411，它对标签机已证明，标签机到 C 的多次调用与 `HeadReads` 的证据等级相同。HAProxy 在请求读完后才写出后端消息（IV-O384），没有流式转发。仍是 nginx 恰好接受两个请求。IV-X-D1 的其他前提与限制不变 | [`iv-x-d2.md`](iv-x-d2.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-A | 信息性响应只有 nginx 生成、没有字段的 `100 Continue`，每个请求至多一个，由 HAProxy 回传（IV-O412、IV-O413，源码阅读，没有 C 合同）。HAProxy 在请求读完后才转发（IV-O384），所以“客户端等到 100 才发送正文”不在模型中。HAProxy 自己生成的 100 与回传的最终响应属于同一请求时，HCC v1 只能给出 `Viol` 或 `Gap`，这是观察接口的限制。满足条件的 nginx 允许写出 100，模型不强制它写出；没有证明响应一定生成或最终到达。IV-X-D2 的其他前提与限制不变 | [`iv-x-d3a.md`](iv-x-d3a.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-B1 | 只有定长请求的流式转发，HAProxy 的流式步骤由源码阅读得到（IV-O414），没有 C 合同。HCC v1 的判定只用于两个请求都到齐之后；请求未到齐时的观察没有构造（IV-O415）。nginx 在正文后到的请求之后继续使用连接（IV-O416）见 IV-X-D3-B1-R。不包括分块正文、提前的最终响应、异常关闭与重试。客户端的策略直接观察 HAProxy 的输出，没有单独的接收与解析（IV-O417）。没有证明正文最终会写出。IV-X-D3-A 中“客户端等到 100 才发送正文不在模型中”这一条已经消除，其他前提与限制不变 | [`iv-x-d3b1.md`](iv-x-d3b1.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-B1-R | 只有 `Content-Length` 定界的请求；nginx 的正文读取步骤由源码阅读得到（IV-O418），没有 C 合同。nginx 在正文到齐之前就回答的情况（IV-O402）见 IV-X-D3-B2-A，分块正文与异常关闭不在内。与旧模型的对应（`NgxLateRun.brought`）不保持时间次序，先后关系另行证明。HCC v1 的判定限于两个已到齐的请求。没有证明正文最终会到达 | [`iv-x-d3b1r.md`](iv-x-d3b1r.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-B2-A | 只有 `Content-Length` 定界的请求，提前的最终响应只由 nginx 生成。nginx 决定连接去向的字段与步骤由源码阅读得到，没有 C 合同；假设处理器在结束请求之前调用过读取或丢弃正文的函数（IV-O419，只限审查过的路径），终止性输入之后不再有字节（IV-O420a），以及 nginx 不再复用这样的连接（IV-O420b）。HCC v1 的判定限于 HAProxy 已写完两个请求的情形，判定不说明剩余正文的去向；请求未写完时没有可用的判定（IV-O415a）。没有证明正文最终会读完或连接最终会关闭 | [`iv-x-d3b2a.md`](iv-x-d3b2a.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-B2-B | 执行域与前提同 IV-X-D3-B2-A，都是函数模型。归属也依赖 IV-O419 与 IV-O420b：连接带着未处理的正文交接之后，归属没有证明。HCC-X v0.1 的 `Safe` 在这一阶段只对具体执行得到，一般定理见 IV-X-D3-B2-C；只覆盖 HAProxy 与 nginx 之间的一跳，响应来源标为 `External`，不主张 HF 上的安全。HCC-X v0.1 不能记录未完成的写出与剩余正文的去向，提前响应后关闭的执行不能判为 `Safe`；观察也没有覆盖 HAProxy 对后端连接关闭的认知。完整两跳见 IV-X-E1 | [`iv-x-d3b2b.md`](iv-x-d3b2b.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-D3-B2-C | 执行域与前提同 IV-X-D3-B2-B，都是函数模型；另外限制了请求的字段名与目标（`HccView.Dom`）。程序拒绝请求之后的状态不在域内。只覆盖 HAProxy 与 nginx 之间的一跳，响应来源标为 `External`，HAProxy 对后端连接关闭的认知没有记录。提前响应后关闭的执行不是已完成的执行，仍不能判为 `Safe`。没有证明执行最终会完成。完整两跳见 IV-X-E1 | [`iv-x-d3b2c.md`](iv-x-d3b2c.md) |

<!-- entry limitations-scope 3500 -->
| 具体实现验证 IV-X-E1 | 执行域与前提同 IV-X-D3-B2-C，都是函数模型；执行域另外排除 HAProxy 自己生成的响应，代理拒绝请求或替换响应时没有整链定理。客户端是按 RFC 9112 读取响应的模型，收到的字节假设有序、无篡改；它的关闭、`101`、未完成响应的解析进度与具体客户端程序没有处理（IV-O417b），发送决定与实际读到的内容之间的因果也没有约束（IV-O417c）。一个客户端连接对一个后端连接，没有分块正文、重试、连接池与其他协议版本。带着未读正文关闭的执行停在 `TGap`。没有证明执行最终会完成 | [`iv-x-e1.md`](iv-x-e1.md) |

<!-- entry limitations-scope 3500 -->
| 语义差分试点 IV-XI | 前提与执行域同 IV-X，都是函数模型，另外只覆盖静止的状态：每个请求都已读完、转发并得到最终响应。未静止的状态不能对应，因为 HF-X 的观察投影不记录读到一半的消息（IV-O422）。构造的执行是串行的，没有逐步模拟（IV-O423）。执行域不含 `Connection` 字段，所以标准偏离中只检验了不加 `Via` 与不更新 `Max-Forwards`（IV-O424）。字段相等只对原样转发的 HTTP/1.1 文本成立，HF-X 层的 `fs_sim` 与 `fsame` 问题仍开放（IV-O421）。协议层证明没有在第二个实例上用过 | [`iv-xi.md`](iv-xi.md) |
| 差分执行语义 IV-XII-A | 前提与执行域同 IV-X，都是函数模型。延伸定理另要求：HAProxy 转发的请求不带 `Connection: close`；运行没有走到 HF-X 没有事件的三种延伸（声明关闭后读完请求、读到关闭声明后仍写出、请求读完后单独生成 1xx，IV-O426）；途中每个状态都在域内（IV-O429）。两条连接的执行是并列的，没有共同的先后，由 IV-XII-C 补上。响应读取进度与来源见下一行 | [`iv-xii-a.md`](iv-xii-a.md) |
| 响应执行语义 IV-XII-B | 执行域与前提同 IV-X，都是函数模型。新字段与新步骤对应真实程序，是新增的可信判断，已在目标版本的源码上人工核实，没有证明（IV-O432）。模型不含 HAProxy 在响应到齐之前就开始转发，也不含带着未写出的输出放弃连接（IV-O433），所以不能回答上游中途关闭时客户端已收到什么。分块正文没有到齐时消费到哪里未知（IV-O427）。从观察到末尾到确认关闭定界响应的终点没有接通（IV-O434）。这里的来源只到输出缓冲区，实际发送见下一行。来源定理不含 HAProxy 自己生成的响应 | [`iv-xii-b.md`](iv-xii-b.md) |
| 联合执行 IV-XII-C | 执行域与前提同上两行，另对每一步要求 `DeltaSent.DFol` 与 `DeltaSent.UFol`：排除 IV-O426 的三种行为，以及关闭写方向后仍取请求、观察到末尾后开始新的请求（IV-O435）。已有联合执行证明覆盖先完成上游响应读取、再生成下游响应的执行域。它对响应流式转发尚无结论，流式转发见下一行；不得将这一先后关系提升为所有 HAProxy 执行的固有性质。HF-X 的生成事件可能晚于程序的生成（IV-O436）。历史从中间状态开始时，此前的先后没有陈述。没有证明联合执行是 `HFXProxy.PRun`，也没有判断这些事实对安全性是否充分 | [`iv-xii-c.md`](iv-xii-c.md) |
| 响应流式转发 IV-XII-D | 执行域与前提同 IV-X，都是函数模型；新步骤已在 HAProxy 3.5.0 源码上人工核对，没有证明。不含分块正文。是否保持客户端连接在写出头部时决定。正在转发的响应不在一次给出全文的 HF-X 执行中；用 HF-X-G9 的执行时见下一行。`DeltaStreamJoint.stream_joint` 只延伸到投影后的历史仍在 IV-XII-C 域内的情形。nginx 模型总是写出 `Content-Length`，关闭定界响应的结论没有组合见证（IV-O438）。`RplyStream.made_at` 的字节来源是可达状态的存在性见证，给定历史上的唯一生成步骤见下一行。没有证明客户端必然观察到末尾，也没有证明流式执行的投影总在 `DeltaJoint.Dom` 内。日志登记的时刻晚于决定归属的时刻，涉及决策依据时须用后者。HF-X 的事件列表不记录实现的读取规则，单独使用它不足以判断边界承诺 | [`iv-xii-d.md`](iv-xii-d.md) |
| 流式联合执行 IV-XII-E | 域 `DeltaFlowJoint.SDom` 逐步给出：历史从没有响应正在转发的状态开始，途中不离开 IV-X 的域，排除 IV-O426 与 IV-O435 的行为；没有证明每次流式执行都在域内。前面的输出没有写完时，执行中的开始事件晚于 HAProxy 的决定，也可能不出现：响应可以在进入执行之前就完成或丢失（IV-O436、`DeltaFlowJoint.done_unseen`、`DeltaFlowJoint.lost_unseen`）；决定的时刻须取 `DeltaFlowJoint.Decided`。HAProxy 在转发头部时的定界决定，在 nginx 一侧的执行中没有事件，只能从历史读出（它是否为强承诺见下一行）。响应已生成、已全部写出、对端已收到足以确定结束的内容是三个独立事实，都不表示客户端已解析并归属响应。不含分块正文与关闭定界响应的组合见证（IV-O438）。没有证明联合执行是 `HFXProxy.PRun`，也没有判断决策是否安全 | [`iv-xii-e.md`](iv-xii-e.md) |
| SD 2.0 事实提取 IV-XII-F | 域同 IV-XII-E。只提取事实：没有证明它们满足 `TRCommon.Core`，也没有证明与 SD 2.0 等价定理所用的代理执行对应，或满足 `TRHistMade.five_enough_u` 的前提（IV-O440），所以不能据此说没有失步，也不能引用 `TRSecure.Secure_b` 代替。强承诺的结论只对定长响应成立：以关闭结束的响应与分块响应在读完头部时没有强承诺（`DeltaFirm.close_no_end`、`DeltaFirm.chunks_not_firm`），且不在域内（IV-O438）；SD 2.0 没有定义响应方向的承诺，因此没有登记。代理自行产生的消息、读到一半的消息没有登记，来源性质只对完整读取的消息成立，没有排除所有无来源的消费。已开始但没有发出字节的请求依赖联合执行的选择，不在事实中（`DeltaFact.start_choice`） | [`iv-xii-f.md`](iv-xii-f.md) |
| 实现没有 SD 2.0 失步 IV-XIII | 函数模型上的结论，执行域与可信前提同 IV-XII-F，没有扩大也没有新增。客户端发送的是合法的定长请求，字段名受限，两个程序都没有拒绝当前请求，所以畸形或有歧义的请求不在内。不含分块与由关闭定界的响应、HAProxy 自己生成的响应、`Connection: close`、缓存、重试、连接池、`CONNECT`、协议升级、HTTP/2 与 HTTP/3；域外的执行没有结论。`TRCommon.Core` 的 `k_stray`、`k_out` 与 `k_cross` 的一部分成立，是因为域内没有相应行为，扩大执行域时须重新证明。读到一半的消息登记为“开头部分”；请求读到一半时预定的终点不是冻结定义中的行为，只在生效时检验。与代理执行 `nine_facts` 的双向等价没有证明（IV-O440 的另一半）。HAProxy 读请求、HAProxy 读响应头部、客户端读响应三种读到一半的状态没有具体见证，不能排除相应分支局部空真（IV-F26）。真实部署没有结论 | [`iv-xiii-a.md`](iv-xiii-a.md)、[`iv-xiii-final.md`](iv-xiii-final.md) |
| 任意一对实现 IV-R1–IV-R6 | `DeltaReuse.no_desync_any` 与 `DeltaGiveUp.no_desync_up` 只有一条客户端连接与一条上游连接（IV-O441）。事实是否忠实、是否有遗漏不在定理中，由每个实例自己证明。nginx + nginx 还没有实例 | [`iv-pair-reuse.md`](iv-pair-reuse.md) |

<!-- entry limitations-scope 3500 -->
| 默认配置覆盖审计 IV-XIV-A（IV1016–IV1025） | 冻结的定理只覆盖默认配置的一个子域。默认可达而没有覆盖的：任意客户端输入与拒绝、HTTP/1.0、分块、`CONNECT` 与升级、304、中止与超时、重试、多条连接与连接池、客户端一侧的明文 HTTP/2。逐项分类见 [`iv-xiv-a.md`](iv-xiv-a.md)（COV-01–COV-53）；清单由人工阅读得到，没有机器检查它完整 |
| 任意字节的客户端 IV-XIV-B（IV1027–IV1042） | 函数模型上的结论。对任意客户端，没有登记客户端写出、提出或使用了什么，所以客户端到 HAProxy 的请求方向不作结论。HAProxy 接受但不在转发模型中的请求（HTTP/1.0、分块、`CONNECT`、`Upgrade`、absolute-form）、目标或 `Host` 不合 RFC 语法却被接受的请求、解析之后的拒绝、nginx 的拒绝、超时、多条连接都仍在域外。头部解析器标志位的前提（IV-O444）对 C 代码没有证明；拒绝的步骤由阅读源码得到 | [`iv-xiv-b.md`](iv-xiv-b.md) |
| 总长未知的请求 IV-XIV-D1（IV1043–IV1052） | 与实现无关的条件定理，加上 HAProxy 读取一侧的可达见证。具体实现是否满足这些条件须另外证明，分块请求见下一行 | [`iv-xiv-d1.md`](iv-xiv-d1.md) |
| 分块请求 IV-XIV-D2-A（IV1053–IV1062） | 函数模型上的结论，只到一个分块请求被 nginx 读完或被放弃为止。它在模型中是连接上的最后一个请求：后面的请求、它的响应与提前响应见下一行。HAProxy 的写出步骤由阅读源码得到（IV-O456）；nginx 的 400、413 与 HAProxy 自己的错误响应在域外 | [`iv-xiv-d2.md`](iv-xiv-d2.md) |
| 分块请求之后的连接 IV-XIV-D2-B（IV1063–IV1072） | 函数模型上的结论，一条客户端连接，一条上游连接。执行域是并集：分块请求之后的连续请求，与随到随转发的响应或 HAProxy 对客户端请求的拒绝不能出现在同一条历史中，由下一行处理；nginx 对请求头部的拒绝在域外（IV-O458）；一条连接上的总字节数有上限。客户端的请求方向不作结论 | [`iv-xiv-d2b.md`](iv-xiv-d2b.md) |
| 统一的执行 IV-XIV-D2-B2（IV1073–IV1084） | 函数模型上的结论。写给客户端的字节都算已交付，客户端部分接收只在 D2-A 的历史中有，所以总的执行域仍是并集（IV-O460，已由 D2-C1 处理）。随到随转发的响应只有带 `Content-Length` 的一种。客户端到 nginx 没有跨两跳的内容定理（IV-O459）；HAProxy 的 trailer 解析器是可信前提（IV-O461）；nginx 对请求头部的拒绝在域外（IV-O458）。失步结论不包括客户端的请求方向 | [`iv-xiv-d2b2.md`](iv-xiv-d2b2.md) |
| 客户端实际接收 IV-XIV-D2-C1（IV1085–IV1095） | 函数模型上的结论；写出、到达与确认是对传输层的抽象，确认的位置不是客户端使用字节的事实。不限制客户端发送字节的定理只覆盖后端通信及代理转发归属，不包含客户端对响应的使用。加入客户端读取的定理有两个未证明的前提：HAProxy 自己生成的响应对客户端的方法是一条严格合法的最终响应（IV-O462），HAProxy 发出的方法与客户端相同（IV-O463）。只登记客户端的部分读取，读完整条响应的登记见下一行。响应只有带 `Content-Length` 的一种 | [`iv-xiv-d2c1.md`](iv-xiv-d2c1.md) |
| 完整读取、分块响应与自产响应 IV-XIV-D2-C2（IV1096–IV1105，评审为 B+） | 函数模型上的结论，步骤由阅读源码得到，没有 C 级证明（IV-O456）。分块响应的 trailer 没有建模（IV-O465）。在目前审查的出厂配置及响应生成路径中，尚未确认存在分块响应的可达执行。分块响应证明属于扩展模型覆盖（IV-O466）。客户端读取的定理沿用两个前提；其中关于自产响应的一个，对由连接直接拒绝的 `HEAD` 不成立，那里保留 IV-F43：函数模型中可达的响应消息边界不一致见证，实际软件行为尚未确认，跨事务影响尚未建立（IV-O467 暂缓）。以关闭连接为末尾的响应仍没有放进连续请求 | [`iv-xiv-d2c2.md`](iv-xiv-d2c2.md) |
| 客户端、HAProxy 与 nginx 按 SD 2.1（DELTA-IV-C，评审为 A−） | 函数模型上的结论，限于一条客户端连接与一条上游连接，执行域同 IV-XIV-D2-C2；没有连接池或多个客户端的结论（DELTA-O52）。程序的具体行为仍是可信前提：阅读源码得到的步骤（IV-O456）、trailer 解析器（IV-O461）、nginx 单次调用的合同与 `Expect` 分支（IV-O444）。客户端写出的内容不是合法请求时，请求的切分按 HAProxy 的读法登记，不说明两者看法相同。IV-F43 是执行域之内的失步，它之后客户端的行为没有研究（IV-O467） | [`delta-iv-c.md`](delta-iv-c.md) |

<!-- entry architecture-relations 6950 -->
| nginx `IStep` ‖ HAProxy `IStepH` → 联合 Profile（IV-I） | 已证（单向；实现侧模型层；nginx 的五个局部合同由五个接口给出） | `IVNgxHapStage.nh_stage_i`、`PCNgxHapStage.nh_stage_profile_dis` | PES 读法已退役，见 [`history.md`](history.md) |

<!-- entry architecture-relations 6960 -->
| nginx `ngx_http_handler`（C，Clight 语义）→ `IStep` 的关闭标志（IV-II-A） | 已证（局部决策；字段传递部分为人工审查） | `KaRun.ka_run_model`、`KaWit.ka_run_exact`、`IVNgxClose.closek_contract`、`KeepLink.close_contract`、`IVNgxCloseConn.ngx_conn_evidence_k` | 提前关闭由 `early` 或 `SClose` 表示，见 [`iv-v2.md`](iv-v2.md) |

<!-- entry architecture-relations 6970 -->
| nginx 头部处理函数与分派 → 参考读者的处理状态 `t_handle`（IV-II-B1） | 已证（单向，条件性；三个处理函数按 VST 合同读出） | `SpecHeadersIn.dispatch_static`、`IVNgxHand.unique_refines`、`IVNgxHand.lines_refine`、`IVNgxHand.hand_contract`、`HandLink.hand_contract_c` | 前提为散列表内容 N8i3（其余处理函数的合同由 IV-II-B4 证明），见 [`iv-v3.md`](iv-v3.md) |

<!-- entry architecture-relations 6980 -->
| nginx 请求行解析函数的指针 → 参考读者的 target `t_target`（IV-II-B2） | 已证（完整 target；解析函数按 VST 合同读出） | `SpecTarget.target_hist`、`IVNgxTarget.target_contract`、`IVNgxTarget.target_graph`、`IVNgxTarget.absolute_uri`、`TargetLink.c_target_of` | URI 只是 absolute-form target 的一部分，两者分开陈述，见 [`iv-v4.md`](iv-v4.md) |

<!-- entry architecture-relations 6990 -->
| nginx 请求行与头部的 Host 处理 → 参考决策 `c_host_ok`、`NgxReq.handle`（IV-II-B3） | 已证（环境没有中止时；函数按 VST 合同读出） | `IVNgxHost.host_contract`、`IVNgxHost.handler_refines`、`IVNgxHost.accepted_hosts`、`IVNgxHost.line_host_wins`、`HostLink.host_line_of`、`SemHost.host_call` | 前提为 N8d3，见 [`iv-v5.md`](iv-v5.md) |

<!-- entry architecture-relations 7000 -->
| nginx 五个局部决策 → 参考决策（IV-II-B4） | 已证（环境没有中止时；关闭决策是 Clight 执行，其余按 VST 合同读出） | `SpecPrhCall.seen_spec`、`IVNgxPrh.handed_over`、`PrhLink.prh_contract_c`、`PrhLink.local_contracts_all`、`PrhLink.conn_profile_all` | 前提为散列表内容 N8i3 与各关系中的环境、表示条件，见 [`iv-v6.md`](iv-v6.md) |

<!-- entry architecture-relations 7010 -->
| nginx 一个请求的五个阶段（同一份状态）→ 参考决策（IV-II-C1） | 已证（单向，对每条运行；环境没有中止时） | `IVNgxState.joint_refines`、`IVNgxState.joint_idec`、`StateLink.joint_refines_c`、`StateLink.joint_exists_c`、`SemLink.lines_state`、`IVNgxObsConn.run_obs` | 前提为散列表内容 N8i3；调用者的行为为人工审查，见 [`iv-v7.md`](iv-v7.md) |

<!-- entry architecture-relations 7020 -->
| nginx 的 VST 合同与 Clight 执行 → 独立的实现语义 `JRun`、`WRun` → 参考决策与连接模型（IV-II-C2-A） | 前一步已证，不加载候选；后一步已证（默认配置；从字节流开始时只含接受的请求） | `SemLink.calls_c`、`IVNgxSemRun.run_is_fun`、`IVNgxSemObs.obs_state`、`IVNgxSemObs.accepted_request`；`IVNgxState.joint_refines`、`IVNgxState.wire_idec` | 三层与独立构建见 [`iv-v8.md`](iv-v8.md) |

<!-- entry architecture-relations 7030 -->
| nginx 的请求行与头部循环的 VST 合同 → 调用者 `CStep` → 从字节流开始的运行 `WRun`（IV-II-C2-B） | 前一步已证（只含这两个循环，处理函数的回答是前提）；后一步已证（完整运行，条件性） | `SemCaller.line_steps`、`SemCaller.head_steps`；`IVNgxCallerRun.caller_refines`、`SemCaller.caller_refines_c` | 头部循环之后的顺序靠阅读，见 [`iv-v9.md`](iv-v9.md) |

<!-- entry architecture-relations 7040 -->
| nginx 两个循环的 VST 合同 → `WRun`，合成一条定理（IV-II-FINAL） | 已证（条件性；到头部循环结束为止） | `SemCaller.contracts_refine`、`SemCaller.line_sure`、`SemCaller.loop_order`、`SemCaller.handled_lines` | 前提为两个合同的连接 `HRel`、处理函数的回答 `Handled`、散列表内容与配置，见 [`iv-final.md`](iv-final.md#iv-f22) |

<!-- entry architecture-relations 7050 -->
| HAProxy 的 C 函数 → 实现语义 → 手写模型 `hap_req`（IV-III-A） | 部分已证：四个 C 函数到接口；阶段运行到 `hap_req`（头部与 trailer 取手写模型）；头部的 C 证明到阶段，含内存中的字段（IV-III-B1、C1，有条件）；头部的续读到运行，从标签机开始（IV-III-C1）；正文的 C 证明到运行（IV-III-B2，有条件）；调用者到请求（IV-III-C2，从 `DStep` 开始；C 循环就是 `DStep` 靠阅读） | `Verif_line.line_post_ret`、`Verif_clen.clen_post_ret`、`HapObs.hrun_result`、`MachStage.body_head`、`MachStage.mach_ok`、`MachBuf.head_return`、`MachInc.mach_inc_ok`、`HapIncObs.inc_run`、`Verif_data.body_parse_msg_data`、`BodyObs.data_run`、`DemuxObs.demux_body_step`、`HapDemuxSem.demux_sem`、`HapFinal.reports_buffer`、`IVHapCand.run_hap_req` | 第一段在 Rocq 9.1.1 中，只有 VST 的公理；缺口见 [`iv-hap-final.md`](iv-hap-final.md#iv144) |

<!-- entry architecture-relations 7055 -->
| nginx 与 HAProxy 的实现语义 → HF 的请求与抽象消息（IV-VI-A） | nginx 已证（以单次调用的合同为条件）；HAProxy 有条件，头部阶段的读法是前提。都只到单个请求，只有一个方向 | `NgxHF.request_same`、`NgxHF.message_same`、`HapHF.hap_same`、`HapHF.hap_message` | 单独的一层，两边都不加载它，见 [`iv-vi-a.md`](iv-vi-a.md) |

<!-- entry architecture-relations 7056 -->
| nginx 与 HAProxy 的调用者 → HS 的连接执行与 `SFDiscard`（IV-VI-B） | 有条件：读取、头部、读取完成（提交）对应，写出与送达是选择的环境；`KProv`、`KFinal`、`KAbandon`、`KAbort`、`KClose` 没有对应的实现事件。nginx 是逐步对应，HAProxy 是状态级对应 | `LifeHS.ngx_sim`、`LifeHS.ngx_client`、`LifeHS.hap_reach`、`LifeHS.hap_client` | 单独的一层，两边都不加载它，见 [`iv-vi-b.md`](iv-vi-b.md) |

<!-- entry architecture-relations 7057 -->
| 两个相继的单请求运行 → HS 的两次提交与 `ProcOrigin`（IV-VI-C） | 有条件：两个运行之间的状态关系是没有证明的前提。nginx 是逐步对应，HAProxy 是状态级对应 | `NgxReuse.two_runs`、`HapReuse.next_input`、`ConnHS.ngx_two`、`ConnHS.hap_two` | 与 IV-VI-B 同一层，见 [`iv-vi-c.md`](iv-vi-c.md) |

<!-- entry architecture-relations 7058 -->
| 缓冲区中间开始的请求 → 单请求的调用者运行（IV-VI-D1） | 逐步对应，无公理；起点 `start_in` 由 nginx 到达是没有证明的前提 | `NgxEntry.sim_step`、`NgxEntry.entry_refines`、`NgxEntry.entry_line` | 与 IV-VI-B 同一层，见 [`iv-vi-d1.md`](iv-vi-d1.md) |

<!-- entry architecture-relations 7059 -->
| `ngx_http_create_request` 的 Clight 执行 → 新请求的初始字段（IV-VI-D2） | C 证明，前提是分配合同；与调用者语义、请求行不变式按同一份记录对接 | `CreateRun.create_request_init`、`NgxInit.reuse_init`、`Verif_process_line_new.line_inv_new` | 与 IV-II-A 的 `ngx_http_handler` 证明同一种方法，见 [`iv-vi-d2.md`](iv-vi-d2.md) |

<!-- entry architecture-relations 7060 -->
| `ngx_http_set_keepalive` 的 Clight 执行 → 后一个请求的缓冲区与初始字段（IV-VI-D3） | C 证明，前提是分配合同与外部函数的写入位置；与调用者语义按同一份记录对接 | `Handoff.keep_handoff`、`Handoff.hand_model`、`NgxHand.hand_reuse`、`ConnHS.ngx_two_hand` | 与 IV-VI-D2 同一个单元，见 [`iv-vi-d3.md`](iv-vi-d3.md) |

<!-- entry architecture-relations 7061 -->
| `ngx_http_discard_request_body`、`ngx_http_copy_pipelined_header` 的 Clight 执行 → `ngx_http_set_keepalive` 入口的剩余字节（IV-VI-D4） | C 证明，前提另加 `memcpy` 与跨阶段的内存保持假设 `Held`；与调用者语义按同一份记录对接 | `BodyEnd.body_handoff`、`BodyEnd.copy_handoff`、`BodyModel.kept_model`、`NgxBody.body_left`、`ConnHS.ngx_two_body` | 与 IV-VI-D2 同一个单元，见 [`iv-vi-d4.md`](iv-vi-d4.md) |

<!-- entry architecture-relations 7062 -->
| 请求行与头部循环的 VST 合同 → 任意起点的调用者运行与正文入口的字节；`ngx_http_set_keepalive` 返回的缓冲区 → 下一请求的循环不变式（IV-VI-D5） | 各自在自己的工具链中证明，按同一份记录对接 | `SemEntry.entry_to_exit`、`NextBuf.buf_model`、`Verif_process_line_new.line_inv_next`、`NgxExit.two_exit`、`ConnHS.ngx_two_exit` | 适配层，不改变实现语义 1.0，见 [`iv-vi-d5.md`](iv-vi-d5.md) |

<!-- entry architecture-relations 7063 -->
| 给定的双请求执行，加上 C 记录 → 两个请求的内容、边界与来源（IV-VI-D6） | 条件性定理，对所有给定的执行；C 记录与执行的对应是前提 | `NgxTwoHS.ngx_two_requests` | 不改变实现语义 1.0，见 [`iv-vi-d.md`](iv-vi-d.md) |

<!-- entry architecture-relations 7064 -->
| 给定的双请求执行 → HF 服务器的连接运行（IV-VI-E） | 条件性定理，HF 状态由 nginx 状态计算 | `NgxTwoHF.ngx_two_taken`、`NgxTwoHF.taken_requests` | 不修改 HF 的定义，见 [`iv-vi-e.md`](iv-vi-e.md) |

<!-- entry architecture-relations 7065 -->
| 给定的双请求执行，加上客户端运行 → HF 的两端运行 → HS 请求方向安全性质（IV-VI-F） | 条件性定理；没有剩余输入时客户端运行由定理给出 | `NgxTwoSafe.ngx_two_safe`、`NgxTwoSafe.ngx_two_safe_drained` | 引用 `HSJoint.hs_conn_no`，不修改 HF、HS 的定义，见 [`iv-vi-f.md`](iv-vi-f.md) |

<!-- entry architecture-relations 7066 -->
| 标签机的头部阶段 → 参考读法；`h1s_destroy`、`h1_recv`、`h1s_new` 的函数模型 → `HReuse` → 任意多个请求与 HS 的执行（IV-VII-A、IV-VII-B） | 条件性定理；函数模型由阅读得到；标签机一侧在另一套工具链中证明，两边编译同一份 `HeadSpec.v`、`HapNext.v` | `HeadMain.mach_reads`、`HapReuse.reuse_derived`、`HapMany.hap_conn`、`HapMode.goes_on` | 适配层，不改变实现语义 1.0，见 [`iv-vii-a.md`](iv-vii-a.md) |

<!-- entry architecture-relations 7067 -->
| 标签机的连接标志 → 参考标志 → `ReqPersists`；HAProxy 的连接执行 → HF 的 `SRun`（IV-VII-C） | 条件性定理；任意有限个请求；`ReqPersists` 是结论 | `HeadMain.mach_flags`、`HapHFConn.flags_persist`、`HapServer.hap_conform` | 响应没有对应；标签机一侧与上层是跨构建对接，见 [`iv-vii-c.md`](iv-vii-c.md) |

<!-- entry architecture-relations 7068 -->
| HAProxy 的连接执行与 HF 客户端 → HF 的 `JRun` → HS 的 `¬ ChainSmuggling`（IV-VII-D） | 条件性定理；任意有限个请求；另有不经过 HF 的直接证明 | `HapSafe.hap_safe`、`HapSafe.hap_safe_texts`、`HapSafe.hap_safe_direct`、`ConnSafe.obs_same` | 一跳，请求方向；见 [`iv-vii-d.md`](iv-vii-d.md) |

<!-- entry architecture-relations 7069 -->
| HAProxy 前端的读取 → 转发决定 → 后端写出 → nginx 的读取（IV360） | **没有证明**；两端已有，中间三个环节缺少语义 | 左端 `HapMany.hap_conn`，右端 `NgxTwoSafe.ngx_two_safe` | 评估，见 [`iv-vii-final.md`](iv-vii-final.md) |

<!-- entry architecture-relations 7070 -->
| HAProxy 前端的读取 → 转发决定 → 后端写出（IV-VIII-A） | 函数模型上已证，单个请求 | `HapForward.forward`；函数模型 `HapHtx.D`、`HapEmit.W` | 条件：IV-O380 到 IV-O383d，见 [`iv-viii-a.md`](iv-viii-a.md)；到 nginx 的读取见 IV-VIII-B1 |

<!-- entry architecture-relations 7071 -->
| HAProxy 的后端写出 → nginx 的读取（IV-VIII-B1） | 两个请求已证；写出字节在连接上的排列是前提 | `HapNgx.hap_ngx_two`；与写方无关的部分 `NgxTwoHS.ngx_two_texts_continuous`、`NgxTwoSafe.text_safe_direct` | 条件见 [`iv-viii-b1.md`](iv-viii-b1.md) 的 IV394 |

<!-- entry architecture-relations 7072 -->
| HAProxy 的转发决定 → 后端连接上的字节排列 R（IV-VIII-B2） | 函数模型上已证，任意多个请求 | `HapBackConn.hap_sent`、`HapBackConn.hap_put`、`HapBackConn.hap_sent_two`；函数模型 `HapBack.bstep` | 条件：IV-O380 到 IV-O389，见 [`iv-viii-b2.md`](iv-viii-b2.md) |

<!-- entry architecture-relations 7073 -->
| 客户端请求 → HAProxy → nginx 接受的请求（IV-VIII-C） | 函数模型上已证，两个请求 | `HapToNgx.content`、`HapToNgx.boundaries`、`HapToNgx.origins`、`HapToNgx.both_hops_safe`；来源绑定 `HapOrigin.sourced` | 条件：IV-O380 到 IV-O390，nginx 接受两个请求，见 [`iv-viii-c.md`](iv-viii-c.md) |

<!-- entry architecture-relations 7074 -->
| HAProxy 到 nginx 的连接 → HF 连接运行（IV-IX-A） | 函数模型上已证，两个请求 | `HapToNgxHF.second_hop_run`、`HapToNgxHF.both_hops_run`；持久条件 `HapKeep.reused_persists` | 条件同 IV-VIII-C；两跳并列时另需第一跳的连接模式证据，见 [`iv-ix-a.md`](iv-ix-a.md) |

<!-- entry architecture-relations 7075 -->
| HAProxy 输出的请求 → HF 代理转发义务 `FwdReq`（IV-IX-B） | 函数模型上逐项已证或已证伪；整体不成立；满足 `HapRules.Simple` 时，在输出记录中补充 `Via` 后成立 | `HapRules.forward_iff`、`HapRules.only_via`、`HapRules.never_forwarded`；第二跳 `HapToNgxRules.hop_rules` | 没有配置规则，执行域同 IV-VIII-A，见 [`iv-ix-b.md`](iv-ix-b.md) |

<!-- entry architecture-relations 7076 -->
| HAProxy 的执行 → SD-II 的转发关联 `FwdC`（IV-X-A） | 前三项在函数模型上已证，任意有限个请求；第四项（响应）没有模型 | `HapFwdC.req_fwdc`、`HapFwdC.fwdc_iff`、`HapFwdC.cut_together`；与 nginx 的同一次执行 `HapFwdHops.hops_fwdc` | 编号层面的关联是前提 IV-O390；`fwdok` 取 `FwdCorr`，见 [`iv-x-a.md`](iv-x-a.md) |

<!-- entry architecture-relations 7077 -->
| HAProxy 到 nginx 的执行 → SD-II `HCC2` 的请求部分（IV-X-B） | 函数模型上已证，剩余条件只涉及未记录的未完成读取；完整 `HCC2` 还缺响应条款 | `HapReqC.request_history`、`HapReqC.first_hop`、`HapReqC.second_hop`、`HapReqC.whole_rest`；`RHop3` 的适配 `HapReqHop3.lift_iff` | 执行域同 `HapToNgx.Hops`，编号层面的关联是前提 IV-O390，见 [`iv-x-b.md`](iv-x-b.md) |

<!-- entry architecture-relations 7078 -->
| HAProxy 的响应状态 → SD-II 的回传记录与完整 `HCC2`（IV-X-C1） | 回传在转发关系之内已在函数模型上证明，任意有限个请求；完整 `HCC2` 有条件，限于两个请求 | `HapRelay.relay_forwarded`、`HapRespSrc.relay_source`、`HapRespObs.history`、`HapRespHop4.wf4`、`HapRespHop4.cons4` | 流的指针关系是前提 IV-O393；服务器与客户端是接口 IV-O397a、IV-O397b、IV-O398，见 [`iv-x-c1.md`](iv-x-c1.md) |
| nginx 的响应生成 → HAProxy 的输出 → 客户端的读取（IV-X-C2） | 已在函数模型上证明，限于两个请求与定长的单个最终响应；服务器接口由定理取代 | `NgxRespGen.gen_source`、`NgxServed.served_made`、`NgxServed.history_ngx`、`HapRespOut.z_at`、`NgxToClient.relayed_read` | 前提 IV-O399b、IV-O400 到 IV-O403；内容保持单独陈述，是条件性的，见 [`iv-x-c2.md`](iv-x-c2.md) |

<!-- entry architecture-relations 7079 -->
| HAProxy 与 nginx 的双向执行 → HCC v1 的判定（IV-X-C2 之二） | 有条件的成功：在 P1 至 P9 下，全部响应都是回传的即为 `Safe`；`Consistent` 与 `Complete` 是充要条件 | `HccLife.hcc_consistent`、`HccLife.hcc_complete`、`HccLife.hcc_safe`、`HccLife.hcc_gap`、`HccLifeWit.judged_safe`、`HccLifeWit.judged_gap` | 前提 IV-O390 到 IV-O405 与 `HccView.Dom`，见 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)；不是 C 代码满足 HCC v1 的证明 |

<!-- entry architecture-relations 7080 -->
| 连接控制状态 → 关闭宣布与复用 → HCC v1 的良构（IV-X-C3） | 已在函数模型上证明；响应数量不限，合并到两跳后限于两个请求 | `NgxClose.crun_n`、`NgxClose.ngx_last`、`HapClose.hrun_z`、`HapClose.hap_last`、`HccClose.last_up`、`HccClose.last_client`、`HccClose.closed_observed`、`HccCloseWit.closes` | 前提 IV-O406、IV-O407 取代 IV-O404，其余同 IV-X-C2 之二，见 [`iv-x-c3.md`](iv-x-c3.md) |

<!-- entry architecture-relations 7081 -->
| 对象生命周期与程序指针 → 请求与响应的编号对应 → HCC v1（IV-X-D1） | 已在函数模型上证明；两个单侧模型不限制请求数量，合并到两跳后限于两个请求 | `NgxJoint.control`、`NgxJoint.requests`、`NgxJoint.two_exec`、`NgxJoint.all_lives`、`HapPtr.simulated_log`、`HapPtr.ptr_bound`、`HapPtr.ptr_relayed`、`HccJoint.joint_observed`、`HccJointWit.head_joint` | 前提 IV-O408 至 IV-O410 取代 IV-O390、IV-O393、IV-O401b，其余同 IV-X-C3，见 [`iv-x-d1.md`](iv-x-d1.md) |

<!-- entry architecture-relations 7082 -->
| 解析进度 → 未完成的读取 `ip` → HCC v1（IV-X-D2） | 已在函数模型上证明；nginx 限于两个已接受的请求与正在读取的第三个 | `HapPartial.partial`、`HapPartial.ahead_fits`、`NgxPartial.partial_in`、`NgxPartial.ngx_ip_in`、`HccPartial.partial_verdict`、`HccPartial.numbers_free`、`HccPartialWit.partial_run` | IV-O391、IV-O392 离开前提，新增 IV-O411，其余同 IV-X-D1，见 [`iv-x-d2.md`](iv-x-d2.md) |

<!-- entry architecture-relations 7083 -->
| 信息性响应 → 多事件的 HCC v1 观察（IV-X-D3-A） | 已在函数模型上证明，限于 nginx 生成的 `100 Continue` 与两个已接受的请求 | `HccInterim.matched`、`HccInterim.relayed_for`、`HccInterim.client_events`、`HccInterim.interim_observed`、`HccMerge.merged`、`HccExpand.mixed_hcc`、`HccInterimWit.twice_safe` | IV-X-D2 的前提与 IV-O412、IV-O413，见 [`iv-x-d3a.md`](iv-x-d3a.md) |

<!-- entry architecture-relations 7084 -->
| 流式转发 → 完整请求的执行 → HCC v1（IV-X-D3-B1） | 已在函数模型上证明，限于定长请求；判定限于两个已到齐的请求 | `HapFeed.projection`、`HapFeed.embedding`、`HapFeedOut.now_put`、`HapFeedSrc.feed_source`、`HccFeed.feed_ngx`、`HccFeed.to_interim`、`HccFeedWit.waits_run` | IV-X-D3-A 的前提与 IV-O414；IV-O380 也用于正在到达的请求，见 [`iv-x-d3b1.md`](iv-x-d3b1.md) |

<!-- entry architecture-relations 7085 -->
| 正文晚到的 nginx 执行 → 先前的 nginx 执行 → HCC v1（IV-X-D3-B1-R） | 已在函数模型上证明，限于定长请求；判定限于两个已到齐的请求 | `NgxLate.no_lag`、`NgxLateRun.brought`、`NgxLateNext.exchange`、`HccLate.late_order`、`HccLate.late_observed`、`HccLateWit.both_wait` | IV-X-D3-B1 的前提与 IV-O418，见 [`iv-x-d3b1r.md`](iv-x-d3b1r.md) |

<!-- entry architecture-relations 7086 -->
| nginx 提前的最终响应 → 剩余正文的去向与连接复用 → HCC v1（IV-X-D3-B2-A） | 已在函数模型上证明，限于定长请求；判定限于 HAProxy 已写完的两个请求 | `NgxEarly.attributed`、`NgxFate.fate_past`、`NgxFate.fate_open`、`NgxFate.reuse_done`、`HccEarly.early_order`、`HccEarly.early_observed`、`HccEarlyWit.early_runs` | IV-X-D3-B1-R 的前提与 IV-O419、IV-O420a、IV-O420b，见 [`iv-x-d3b2a.md`](iv-x-d3b2a.md) |

<!-- entry architecture-relations 7087 -->
| 客户端 ‖ HAProxy ‖ nginx 的执行（请求可以未完成）→ 响应归属与正文字节的状态 → HCC-X v0.1（IV-X-D3-B2-B） | 归属与字节状态已在函数模型上证明，限于定长请求；HCC-X 的判定限于具体执行 | `HapNums.forwarded`、`HccWhose.same_event`、`HccWhose.whose`、`HccOctets.where_is`、`HccOctets.closed_run`、`HccEarlyRun.run_all`、`HccXRun.run_seen` | 同 IV-X-D3-B2-A，见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md) |

<!-- entry architecture-relations 7087 -->
| HAProxy ‖ nginx 的任意执行 → HCC-X v0.1 的观察与判定（IV-X-D3-B2-C） | 一般定理，已在函数模型上证明；一跳，限于定长请求 | `HccXSeen.seen`、`NgxSpans.life_place`、`HapSpans.texts_now`、`HccXSafe.fits`、`HccXSafe.never_viol`、`HccXSafe.safe_iff`、`HccXSafe.settled_whose` | 同 IV-X-D3-B2-B，另加 `HccView.Dom`，见 [`iv-x-d3b2c.md`](iv-x-d3b2c.md) |

<!-- entry architecture-relations 7087 -->
| 客户端 ‖ HAProxy ‖ nginx 的任意执行 → HCC-X v0.1 的两跳观察、转发记录与整链判定（IV-X-E1） | 一般定理，已在函数模型上证明；两跳，限于定长请求 | `HccTwoSeen.seen_two`、`HccClient.client_matches`、`HccTwoFirst.first_never_viol`、`HccTwoSafe.proxy_evidence`、`HccTwoSafe.two_never_viol`、`HccTwoSafe.two_safe_iff` | 同 IV-X-D3-B2-C，另加没有 HAProxy 自己生成的最终响应，见 [`iv-x-e1.md`](iv-x-e1.md) |

<!-- entry architecture-relations 7087 -->
| 两跳各自的判定 ↔ 整链判定（IV-X-FINAL） | 执行域内等价，已证；一般观察中不成立，已有反例 | `HccTwoFinal.two_hop_final`、`HccTwoFinal.chain_of_hops`、`HccTwoFinal.hops_not_chain` | 同 IV-X-E1，见 [`iv-x-final.md`](iv-x-final.md) |

<!-- entry architecture-relations 7087 -->
| IV-X 的两跳执行 → HF-X 代理执行加显式差分 → 协议安全定理（IV-XI） | 一般定理，限于静止状态 | `DeltaFinal.state_cover`、`DeltaTwo.two_safe`、`DeltaFinal.state_safe`、`DeltaClauses.covered_iff`、`DeltaWit.crossed_run` | 同 IV-X-E1，另加静止，见 [`iv-xi.md`](iv-xi.md) |
| IV-X 的运行 → 两条连接的 HF-X 执行加读取进度，双向，沿运行延伸（IV-XII-A） | 一般定理，任意可达状态，不要求静止 | `DeltaBoth.two_on`、`DeltaUp.up_shows`、`DeltaDown.down_shows`、`DeltaBoth.linked`、`DeltaBoth.declared_actual` | 同 IV-X-E1；延伸另加 `DeltaBoth.Both_follow`，见 [`iv-xii-a.md`](iv-xii-a.md) |
| IV-X 的运行 ↔ 加上响应读取进度与关闭时刻的运行（IV-XII-B） | 一般定理，两个方向，逐步 | `RplyPlus.path_down`、`RplyPlus.path_up`；到 HF-X 的位置 `DeltaReply.up_places`、`DeltaReply.up_looks`、`DeltaReply.down_places`、`DeltaReply.down_looks` | 投影同 IV-X；到 HF-X 的位置要求 `HccTwoFirst.Env2`，见 [`iv-xii-b.md`](iv-xii-b.md) |
| 给定历史 → 两条连接的联合执行，带共同先后与来源（IV-XII-C） | 一般定理，域内任意历史，随历史延伸 | `DeltaJoint.joint_there`、`DeltaJoint.joint_on`、`DeltaJoint.joint_shows`、`DeltaJoint.joint_linked` | `DeltaJoint.Dom`：`HccTwoFirst.Env2`、`DeltaUp.Stays`、`DeltaSent.DFol`、`DeltaSent.UFol`，见 [`iv-xii-c.md`](iv-xii-c.md) |
| 加上读取进度的运行 ⪯ 响应流式转发的运行（IV-XII-D） | 一般定理。原运行都是流式运行；流式运行的每一步是原运行的若干步；没有响应在转发时两者相同 | `RplyStream.waits_too`、`RplyStream.steps_down`、`RplyStream.between`；到联合执行 `DeltaStreamJoint.stream_joint` | 到联合执行另要求 `DeltaJoint.Dom`；正在转发的响应不在内，见 [`iv-xii-d.md`](iv-xii-d.md) |
| 给定流式历史 → 联合执行，客户端一侧逐次生成响应（IV-XII-E） | 一般定理，域内任意历史，随历史延伸，含未完成的响应 | `DeltaFlowOn.flow_on`、`DeltaFlowJoint.sjoint_there`、`DeltaFlowJoint.sjoint_on`、`DeltaFlowJoint.sjoint_shows`、`DeltaFlowJoint.exec_runs` | `DeltaFlowJoint.SDom`；客户端一侧用 `HXGrowFrame.SRun`，见 [`iv-xii-e.md`](iv-xii-e.md) |
| 实现历史 → SD 2.0 的事实（IV-XII-F） | 一般定理，域内任意历史；只到事实，不含安全判定 | `DeltaFact.down_view_is`、`DeltaFact.up_view_is`、`DeltaFactTR.facts_iv_free`、`DeltaFactTR.facts_iv_kept`、`DeltaFactTR.answers_there` | `DeltaFlowJoint.SDom`，见 [`iv-xii-f.md`](iv-xii-f.md) |
| 实现历史 → 没有 SD 2.0 失步（IV-XIII） | 一般定理，域内任意历史，含未完成与中止的；函数模型 | `DeltaNoDesync.haproxy_nginx_sd2_no_desync`、`DeltaNoDesync.iv_core`、`DeltaNoDesync.iv_backed`、`DeltaNoDesync.iv_sourced` | `DeltaFlowJoint.SDom` 与 IV-X 的可信前提；用 `TRHistMade.five_enough_u`，见 [`iv-xiii-a.md`](iv-xiii-a.md)、[`iv-xiii-final.md`](iv-xiii-final.md) |
| 消息位置、读写边界、交换身份、转发来源及关闭行为满足规定的结构一致性条件 → 没有 SD 2.0 失步（任意一对实现） | 一般定理，对任意一对实现；不使用任何实现的常量 | `DeltaReuse.no_desync_any` | `DeltaLaid.Laid` 与部分读取的两个条件，由实例证明；见 [`iv-pair-reuse.md`](iv-pair-reuse.md) |
| 任意字节的客户端、HAProxy 接受或拒绝 → HAProxy 到 nginx 一跳没有 SD 2.0 失步（IV-XIV-B） | 一般定理，`DeltaAnySafe.Wide` 内任意历史；函数模型；客户端的请求方向不作结论 | `DeltaAnySafe.any_no_desync`、`DeltaAnyOld.old_wide`、`DeltaAnyWit.refused_run` |
| 含有总长未知的请求的事实满足推广后的条件 → 没有 SD 2.0 失步（IV-XIV-D1） | 一般定理，任意一对实现；具体实现须另证条件 | `DeltaPend.no_desync_g`、`DeltaPendTab.table_laid_g`、`DeltaPend.laid_embeds` |
| HAProxy 转发一个分块请求、nginx 读取它 → 读完的位置与写完的位置相同，HAProxy 到 nginx 一跳没有 SD 2.0 失步（IV-XIV-D2-A） | 一般定理，`DeltaChunkSafe.Cwide` 内任意历史；函数模型；分块请求是连接上的最后一个请求；客户端的请求方向不作结论 | `DeltaChunkRun.read_whole`、`DeltaChunkSafe.chunk_no_desync`、`DeltaChunkWit.both_ways` |
| 一条保持的连接上任意有限个请求，按长度或分块 → nginx 读完的第 n 个就是 HAProxy 写出的第 n 个，HAProxy 到 nginx 一跳没有 SD 2.0 失步（IV-XIV-D2-B） | 一般定理，`DeltaSeqWide.Either` 内任意历史；函数模型；客户端的请求方向不作结论 | `DeltaSeqAll.seq_took`、`DeltaSeqAns.answers`、`DeltaSeqWide.either_no_desync`、`DeltaSeqWit.three_moments` |
| 同一条历史中有连续请求、随到随转发的响应与 HAProxy 的拒绝 → HAProxy 到 nginx 一跳以及转发与回传的归属没有 SD 2.0 失步（IV-XIV-D2-B2） | 一般定理，`DeltaMixWide.Every` 内任意历史；函数模型；写给客户端的字节都算已交付；客户端的请求方向不作结论 | `DeltaMixSafe.mix_no_desync`、`DeltaMixAll.mix_passed`、`DeltaMixWide.every_no_desync`、`DeltaMixWit.three_moments` |
| 客户端只收到响应的一部分，连接两端可在任何时刻结束，与连续请求在同一条历史中 → 不限制客户端发送的字节，已覆盖的后端通信及代理转发归属没有 SD 2.0 失步；另在两个前提下，客户端自己读到的部分属于它数到的请求，加入这些使用之后仍没有失步（IV-XIV-D2-C1） | 一般定理，`DeltaRecvWide.Each` 内任意历史；函数模型；客户端读取一条另有前提 `Tells` 与 `Own_ok`；客户端的请求方向不作结论 | `DeltaRecv.recv_no_desync`、`DeltaCliRead.cli_no_desync`、`DeltaRecvWide.each_no_desync`、`DeltaCliReadWit.reads_in_part` |
| nginx 以分块回答，HAProxy 边读边以自己的分块转发，与连续请求在同一条历史中；客户端读到一部分或读完整条响应 → 每条响应仍属于原来的请求，没有 SD 2.0 失步（IV-XIV-D2-C2，评审为 B+） | 一般定理，`DeltaRecv.Rwide` 内任意历史；函数模型；客户端读取一条另有前提 `Tells` 与 `Own_ok`；客户端的请求方向不作结论 | `DeltaMixJoint.now_in`、`DeltaCliWhole.whole_no_desync`、`DeltaRespWit.chunks_whole`、`DeltaCliWholeWit.reads_both` |
| 客户端 → HAProxy → nginx 的实现记录 ↔ SD 2.1 的一条链路（DELTA-IV-C，评审为 A−） | 一般定理，任意可达状态，逐八位组；失步当且仅当客户端对响应边界的看法不同。函数模型；一条客户端连接，一条上游连接 | `HcUp.up_duties`、`HcUp.up_reached`、`HcHop.hop_link`、`HcHop.hop_only`、`HcCut.strict_client`、`HcHop.head_hop` |

<!-- entry guide-paths 8200 -->

### 具体实现验证 IV

<!-- entry guide-paths 8210 -->

1. [`history.md`](history.md) 中 IV-I 的退役记录；组合定理现在读 `implementations/nginx/bridge/IVNgxHapStage.v`，前置阅读是 [`pc-final.md`](pc-final.md)。

<!-- entry guide-paths 8220 -->
2. [`iv-v2.md`](iv-v2.md)：IV-II-A 试点报告。先读三个问题与 IV19 的拆分表。代码从 `implementations/nginx/bridge/IVNgxClose.v` 读起，再读 `implementations/nginx/proofs/ngx_http_handler-proof/KaDefs.v` 与 `KaRun.v`，最后读合并两者的 `implementations/nginx/e2e/KeepLink.v`。`nh_pes` 中参考读取器的含义见 [`iv-reference-reader.md`](iv-reference-reader.md)。

<!-- entry guide-paths 8230 -->
3. [`iv-v3.md`](iv-v3.md)：IV-II-B1 报告。先读 IV21 的分解表与 IV28 的剩余合同。代码从 `implementations/nginx/model/SpecHeadersIn.v` 读起，再读 `implementations/nginx/bridge/IVNgxHand.v`，最后读 `implementations/nginx/e2e/HandLink.v`。

<!-- entry guide-paths 8240 -->
4. [`iv-v4.md`](iv-v4.md)：IV-II-B2 报告。先读 IV31 的表，它区分原始 target、URI 与 Profile 的观察值。代码从 `implementations/nginx/model/SpecTarget.v` 读起，再读 `implementations/nginx/bridge/IVNgxTarget.v`，最后读 `implementations/nginx/e2e/TargetLink.v`。

<!-- entry guide-paths 8250 -->
5. [`iv-v5.md`](iv-v5.md)：IV-II-B3 报告。先读 IV45 的六种结局与 IV47 的观察边界。代码从 `implementations/nginx/model/SpecHostCheck.v` 与 `SpecProcessHost.v` 读起，再读 `implementations/nginx/bridge/IVNgxHost.v` 与 `implementations/nginx/proofs/ngx_http_process_host-proof/HostDefs.v`，最后读 `implementations/nginx/e2e/HostLink.v`。

<!-- entry guide-paths 8260 -->
6. [`iv-v6.md`](iv-v6.md)：IV-II-B4 报告。先读“剩余条件一览”与 IV-F10。代码从 `implementations/nginx/model/SpecPrhCall.v` 读起，再读 `implementations/nginx/bridge/IVNgxPrh.v`，最后读 `implementations/nginx/e2e/PrhLink.v`。

<!-- entry guide-paths 8270 -->
7. [`iv-v7.md`](iv-v7.md)：IV-II-C1 报告。先读开头的两个定理与“剩余的人工前提”。代码从 `implementations/nginx/bridge/IVNgxReqState.v` 读起，再读 `implementations/nginx/bridge/IVNgxState.v`，然后读 `implementations/nginx/e2e/StateMem.v`，最后读 `implementations/nginx/e2e/StateLink.v`。

<!-- entry guide-paths 8280 -->
8. [`iv-v8.md`](iv-v8.md)：IV-II-C2-A 报告，只想使用 nginx 的实现语义、不接触任何候选理论时从这里开始。先读“核心问题”与“接口、覆盖与可信前提”。代码从 `implementations/nginx/bridge/IVNgxReqState.v`（状态、配置、联合运行）读起，再读 `implementations/nginx/bridge/IVNgxSemRun.v` 与 `implementations/nginx/bridge/IVNgxSemObs.v`；`wire_example` 是一个从字节流开始的完整例子。

<!-- entry guide-paths 8290 -->
9. [`iv-v9.md`](iv-v9.md)：IV-II-C2-B 报告，想知道 nginx 怎样一步步处理一个请求、哪些顺序已证明时读这一份。先读“核心结论”、IV81 的审计表与 IV90 的状态表。代码从 `implementations/nginx/bridge/IVNgxCaller.v`（阶段与转换）读起，再读 `implementations/nginx/bridge/IVNgxCallerRun.v`；`pieces_example` 是分五次读取的完整例子。

<!-- entry guide-paths 8300 -->
10. [`iv-final.md`](iv-final.md)：nginx 阶段性闭合报告。想判断 nginx 的结论能用到哪里、还依赖什么时，先读这一份：IV-F25 是覆盖矩阵，IV-F23 是剩余前提与可信基，IV-F26 是给候选理论的接口与使用条件。代码从 `implementations/nginx/bridge/IVNgxCaller.v` 的 `outcome_of` 与 `may_cut` 读起，再读 `implementations/nginx/e2e/SemCaller.v` 的 `contracts_refine`。

<!-- entry guide-paths 8310 -->
11. [`iv-hap-v1.md`](iv-hap-v1.md)：HAProxy 的独立实现语义。想知道 HAProxy 的结论依赖什么、还缺什么时先读 IV100 的覆盖矩阵。代码从 `implementations/haproxy/model/HapState.v` 的 `hapreq` 与 `HStage` 读起，再读 `HapObs.v` 的 `hrun_done` 与 `hrun_result`；与参考模型的关系在 `implementations/haproxy/bridge/IVHapCand.v`。

<!-- entry guide-paths 8320 -->
12. [`iv-hap-v2.md`](iv-hap-v2.md)：HAProxy 头部解析的 C 证明怎样成为语义中的一个阶段。先读 IV101 的对照表与缺口，再读 `implementations/haproxy/h1/theories/MachStage.v` 的 `mach_ok` 与 `body_head`。

<!-- entry guide-paths 8330 -->
13. [`iv-hap-v3.md`](iv-hap-v3.md)：HAProxy 正文处理的 C 证明。先读 IV111 的发现与 IV115 的三种结束，再读 `implementations/haproxy/theories/Verif/BodySpecs.v` 的 `h1_parse_msg_data_spec` 与 `BodyObs.v` 的 `data_run`；一次调用在语义中是什么，见 `model/HapBody.v` 的 `BodyRun`。

<!-- entry guide-paths 8340 -->
14. [`iv-hap-v4.md`](iv-hap-v4.md)：HAProxy 分多次读取头部时会发生什么。先读 IV121 的发现与 IV126 的四个问题，再读 `implementations/haproxy/model/HapInc.v` 的 `IncOk` 与 `HapIncObs.v` 的 `inc_run`、`quiet_result`；标签机怎样满足它，见 `h1/theories/MachInc.v` 的 `mcall`。想找分段方式影响结果的地方，看 `MachIncWit.v`。

<!-- entry guide-paths 8350 -->
15. [`iv-hap-v5.md`](iv-hap-v5.md)：HAProxy 的调用者怎样把各阶段组成一个请求。先读 IV131 的发现与 IV138 的五种结束，再读 `implementations/haproxy/model/HapDemux.v` 的 `DStep` 与 `HapDemuxSem.v` 的 `RSem`、`demux_sem`；完整的运行见 `h1/theories/MachDemux.v` 的 `run_ok`。

<!-- entry guide-paths 8360 -->
16. [`iv-hap-final.md`](iv-hap-final.md)：HAProxy 部分的总结，只想使用结论时从这里开始。IV142 是证明链，IV144 是剩余前提，IV149 说明怎样引用。对应的文件是 `implementations/haproxy/model/HapFinal.v`。

<!-- entry guide-paths 8370 -->
17. [`iv-iv.md`](iv-iv.md)：在自己的研究中使用 nginx 或 HAProxy 的实现语义时，先读 IV157 与 IV158，再看例子 `implementations/interfaces/IVBoth.v`。

<!-- entry guide-paths 8380 -->
18. [`iv-v-a.md`](iv-v-a.md)：需要“每次接受都消费输入”或“同一条流只有一个接受结果”时，从 IV165 与 IV170 的引用清单开始。

<!-- entry guide-paths 8390 -->
19. [`iv-v-b.md`](iv-v-b.md)：需要“nginx 写给上游的字节怎样分段”时，先看三个时点与 IV172 的前提，再看 IV180 的引用清单。

<!-- entry guide-paths 8395 -->
20. [`iv-vi-a.md`](iv-vi-a.md)：需要“nginx 读到的就是 HTTP 规定的那个请求”时，先看开头的义务表与 IV188 的方向，再看引用清单。对应的文件是 `implementations/conformance/NgxHF.v`。

<!-- entry guide-paths 8396 -->
21. [`iv-vi-b.md`](iv-vi-b.md)：需要“一个请求占用哪些字节、何时算读完、什么不能算放弃”时，先看 IV191 的事件表与 IV199 的四点说明，再看引用清单。对应的文件是 `implementations/lifecycle/NgxLife.v`、`HapLife.v` 与 `LifeHS.v`。

<!-- entry guide-paths 8397 -->
22. [`iv-vi-c.md`](iv-vi-c.md)：需要“同一连接上第二个请求从哪里开始”时，先看 IV204、IV205 的缺失合同，再看引用清单中每条的前提。对应的文件是 `implementations/lifecycle/NgxReuse.v`、`HapReuse.v` 与 `ConnHS.v`。

<!-- entry guide-paths 8398 -->
23. [`iv-vi-d1.md`](iv-vi-d1.md)：需要“流水线中的后续请求从缓冲区哪里开始”时，看 IV211 的两种初始状态与 IV220 的剩余合同。对应的文件是 `implementations/lifecycle/NgxEntry.v`。

<!-- entry guide-paths 8399 -->
24. [`iv-vi-d2.md`](iv-vi-d2.md)：需要“新请求的字段从哪里来”时，先看 IV224 的分配合同与 IV229 的前提表。代码从 `implementations/nginx/model/SpecRequestInit.v` 读起，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `ReqMem.v`、`InitRun.v` 与 `CreateRun.v`。

<!-- entry guide-paths 8400 -->
25. [`iv-vi-d3.md`](iv-vi-d3.md)：需要“后一个请求从哪些字节开始”时，先看 IV240 的覆盖表与 C 定理的前提。代码先读 `implementations/nginx/model/SpecHandoff.v`，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `Cells.v`、`KeepRun.v` 与 `Handoff.v`。

<!-- entry guide-paths 8401 -->
26. [`iv-vi-d4.md`](iv-vi-d4.md)：需要“正文之后的字节怎样留到下一个请求”时，先看 IV241 的观察位置与 IV250 的覆盖表，再看 IV249 中 `Left` 换成了什么。代码先读 `implementations/nginx/model/SpecBodyEnd.v`，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `BodyEnd.v`，最后读 `implementations/lifecycle/NgxBody.v`。

<!-- entry guide-paths 8402 -->
27. [`iv-vi-d5.md`](iv-vi-d5.md)：需要“各段 C 证明之间还差什么”时，先看 IV251 的对应表与 IV260 的前提清单。代码先读 `implementations/nginx/model/SpecJoin.v` 与 `implementations/lifecycle/NgxExit.v`，再读 `implementations/nginx/e2e/SemEntry.v`。

<!-- entry guide-paths 8403 -->
28. [`iv-vi-d.md`](iv-vi-d.md)：nginx 双请求结论的总入口。先看量化方向与 IV269 的前提清单，再读 `implementations/lifecycle/NgxTwo.v` 与 `implementations/lifecycle/NgxTwoHS.v`；要转到 HF 连接语义时看 IV270。

<!-- entry guide-paths 8404 -->
29. [`iv-vi-e.md`](iv-vi-e.md)：nginx 满足 HF 的哪些连接级义务。先看 IV280 的状态表，再读 `implementations/lifecycle/NgxTwoHF.v`；偏差见 `implementations/lifecycle/HFWit.v`。

<!-- entry guide-paths 8405 -->
30. [`iv-vi-f.md`](iv-vi-f.md)：从 nginx 的执行到 HS 安全性质的完整证明链。先看 IV290 的环节表与剩余前提，再读 `implementations/lifecycle/NgxTwoSafe.v`；见证与适用边界在 `implementations/lifecycle/SafeWit.v`。

<!-- entry guide-paths 8406 -->
31. [`iv-vii-a.md`](iv-vii-a.md)：HAProxy 怎样在一条连接上依次读取多个请求。先看 IV292 的分解与 IV310 的前提，再读 `implementations/haproxy/bridge/HapNext.v` 与 `implementations/lifecycle/HapMany.v`；关心读方何时停止读取时看 `implementations/haproxy/bridge/HapMode.v`，关心代理组合时看 IV307、IV308。

<!-- entry guide-paths 8407 -->
32. [`iv-vii-c.md`](iv-vii-c.md)：HAProxy 的连接复用为什么满足 HF 的持久连接条件。先看 IV320 的三步，再读 `implementations/haproxy/bridge/HapStream.v` 与 `implementations/lifecycle/HapServer.v`；与 nginx 的差别见 IV329。

<!-- entry guide-paths 8408 -->
33. [`iv-vii-d.md`](iv-vii-d.md)：怎样把 HS 的安全性质迁移到一个实现。先读与实现无关的 `implementations/lifecycle/ConnSafe.v`，再读 `HapSafe.v`；两条证明路线所需前提的对照见 IV348。

<!-- entry guide-paths 8409 -->
34. [`iv-vii-final.md`](iv-vii-final.md)：要引用 HAProxy 的连接级结论时先读这一篇。IV351 是引用接口，IV352 与 IV353 是必须一并写出的限制与前提；IV360 说明 HAProxy 到 nginx 的组合还缺什么。

<!-- entry guide-paths 8410 -->
35. [`iv-viii-a.md`](iv-viii-a.md)：HAProxy 如何把读到的请求写给服务器。先读 IV382 的关口评估与 IV381 的可信前提，再读 `implementations/haproxy/bridge/HapHtx.v`、`implementations/haproxy/bridge/HapEmit.v`（函数模型）与 `implementations/lifecycle/HapForward.v`（结论）。

<!-- entry guide-paths 8411 -->
36. [`iv-viii-b1.md`](iv-viii-b1.md)：一个实现写出的字节如何成为另一个实现的输入。先读 IV394 的剩余前提，再读 `implementations/lifecycle/HapNgx.v`；只需要 nginx 一侧、写方任意时，读 `implementations/lifecycle/NgxTwoHS.v` 中关于 `TextJoined` 的部分。

<!-- entry guide-paths 8412 -->
37. [`iv-viii-b2.md`](iv-viii-b2.md)：多个请求如何排在一条后端连接上。先读 IV397 的三个层次与 IV411 的前提，再读 `implementations/haproxy/bridge/HapBack.v`（函数模型）与 `implementations/lifecycle/HapBackConn.v`（定理）。

<!-- entry guide-paths 8413 -->
38. [`iv-viii-c.md`](iv-viii-c.md)：两个客户端请求经过 HAProxy 到 nginx 的端到端对应。先读 IV413 的执行域与 IV417 的调度规则，再读 `implementations/lifecycle/HapOrigin.v`（来源）与 `implementations/lifecycle/HapToNgx.v`（三组定理）。

<!-- entry guide-paths 8414 -->
39. [`iv-ix-a.md`](iv-ix-a.md)：第二跳的 HF 连接运行。先读“输出为什么持久”与 `implementations/lifecycle/HapKeep.v`，再读 `implementations/lifecycle/NgxTextHF.v`（任意文本）与 `implementations/lifecycle/HapToNgxHF.v`（组合）。

<!-- entry guide-paths 8415 -->
40. [`iv-ix-b.md`](iv-ix-b.md)：HAProxy 的转发与 HF 的 18 项代理义务。先读义务状态表，再读 `implementations/lifecycle/HapRules.v`；连接选项的改写见 `implementations/lifecycle/HapOptions.v`，反例与见证见 `implementations/lifecycle/HapRulesWit.v`。

<!-- entry guide-paths 8416 -->
41. [`iv-ix-final.md`](iv-ix-final.md)：HAProxy 到 nginx 请求方向的总报告，IV-VIII 与 IV-IX 的入口。只想引用结论时从这里开始，总陈述在 `implementations/lifecycle/HapToNgxFinal.v`。

<!-- entry guide-paths 8417 -->
42. [`iv-x-a.md`](iv-x-a.md)：IV-X-A 报告。先读六个关口问题与 IV529 的责任表，再从 `implementations/lifecycle/HapFwdC.v` 的 `req_fwdc` 读起；前置阅读是 [`sd-ii-r-v2.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-r-v2.md) 与 [`iv-ix-final.md`](iv-ix-final.md)。

<!-- entry guide-paths 8418 -->
43. [`iv-x-b.md`](iv-x-b.md)：IV-X-B 报告。先读主定理与 IV558 的表，再从 `implementations/lifecycle/HapReqC.v` 的 `request_history` 读起；与实现无关的请求投影在 `implementations/lifecycle/ReqProj.v`。前置阅读是 [`iv-x-a.md`](iv-x-a.md)。

<!-- entry guide-paths 8419 -->
44. [`iv-x-c1.md`](iv-x-c1.md)：IV-X-C1 报告。先读主定理与 IV569 的前提表，再从 `implementations/lifecycle/HapRelay.v` 的步骤与 `relay_forwarded` 读起，反例在 `implementations/lifecycle/HapRelayRules.v`。前置阅读是 [`iv-x-b.md`](iv-x-b.md)。
45. [`iv-x-c2.md`](iv-x-c2.md)：IV-X-C2 报告。先读主定理与 IV600 的前提表，再读 `implementations/lifecycle/NgxRespGen.v` 的步骤、`implementations/lifecycle/HapRespOut.v` 的 `hap_text` 与 `implementations/lifecycle/NgxToClient.v` 的 `relayed_read`。前置阅读是 [`iv-x-c1.md`](iv-x-c1.md)。

<!-- entry guide-paths 8420 -->
46. [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)：IV-X-C2 与 HCC v1 的对接。先读主定理与 IV629 的前提清单，再读 `implementations/lifecycle/HccLife.v` 开头的四份视图与 `hcc_obs`。前置阅读是 [`iv-x-c2.md`](iv-x-c2.md) 与 `theories/HCCv1.v`。

<!-- entry guide-paths 8421 -->
47. [`iv-x-c3.md`](iv-x-c3.md)：IV-X-C3 报告。先读 IV632 的四种事实与 IV658 的非等价审查，再读 `implementations/lifecycle/NgxClose.v` 的 `crun`、`implementations/lifecycle/HapClose.v` 的 `hrun` 与 `implementations/lifecycle/HccClose.v` 的 `closed_observed`。前置阅读是 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)。

<!-- entry guide-paths 8422 -->
48. [`iv-x-d1.md`](iv-x-d1.md)：IV-X-D1 报告。先读 IV662 的共同字段表与 IV671 的指针表，再读 `implementations/lifecycle/NgxJoint.v` 的 `jstep`、`implementations/lifecycle/HapPtr.v` 的 `pstep` 与 `implementations/lifecycle/HccJoint.v` 的 `Joint`。前置阅读是 [`iv-x-c3.md`](iv-x-c3.md)。

<!-- entry guide-paths 8423 -->
49. [`iv-x-d2.md`](iv-x-d2.md)：IV-X-D2 报告。先读 IV693 的五种事实与 IV719 的状态表，再读 `implementations/lifecycle/HapPartial.v` 的 `hap_ip`、`implementations/lifecycle/NgxPartial.v` 的 `ngx_ip` 与 `implementations/lifecycle/HccPartial.v` 的 `Reading`。前置阅读是 [`iv-x-d1.md`](iv-x-d1.md)。

<!-- entry guide-paths 8424 -->
50. [`iv-x-d3a.md`](iv-x-d3a.md)：IV-X-D3-A 报告。先读 IV723 的三类信息性响应与 IV729 的执行域，再读 `implementations/lifecycle/NgxInterim.v` 的 `istep`、`implementations/lifecycle/HapInterim.v` 的 `qstep` 与 `implementations/lifecycle/HccInterim.v` 的 `IJoint`。前置阅读是 [`iv-x-d2.md`](iv-x-d2.md)。

<!-- entry guide-paths 8425 -->
51. [`iv-x-d3b1.md`](iv-x-d3b1.md)：IV-X-D3-B1 报告。先读 IV742 的三个时刻与 IV750 的执行域，再读 `implementations/lifecycle/HapFeed.v` 的 `sstep`、`implementations/lifecycle/HapFeedOut.v` 的 `body_prefix` 与 `implementations/lifecycle/HccFeedWit.v` 的 `waits_run`。前置阅读是 [`iv-x-d3a.md`](iv-x-d3a.md)。

<!-- entry guide-paths 8426 -->
52. [`iv-x-d3b1r.md`](iv-x-d3b1r.md)：IV-X-D3-B1-R 报告。先读 IV772 的两个程序状态与 IV780 的执行域，再读 `implementations/lifecycle/NgxLate.v` 的 `rstep`、`implementations/lifecycle/NgxLateNext.v` 的 `exchange` 与 `implementations/lifecycle/HccLateWit.v` 的 `both_wait`。前置阅读是 [`iv-x-d3b1.md`](iv-x-d3b1.md)。

<!-- entry guide-paths 8427 -->
53. [`iv-x-d3b2a.md`](iv-x-d3b2a.md)：IV-X-D3-B2-A 报告。先读 IV803 的状态与 IV810 的执行域，再读 `implementations/lifecycle/NgxFate.v` 的 `fate_open` 与 `reuse_done`、`implementations/lifecycle/HccEarlyWit.v` 的 `early_runs`，最后读 IV829 的缺口。前置阅读是 [`iv-x-d3b1r.md`](iv-x-d3b1r.md)。

<!-- entry guide-paths 8428 -->
54. [`iv-x-d3b2b.md`](iv-x-d3b2b.md)：IV-X-D3-B2-B 报告。先读 IV840 的主定理与 IV839 的前提审计，再读 IV855 的判定表与 IV859 的原因分类。代码先读 `implementations/lifecycle/HccWhose.v` 的 `whose`，再读 `implementations/lifecycle/HccXRun.v` 的文件头与 `run_seen`。前置阅读是 [`iv-x-d3b2a.md`](iv-x-d3b2a.md)。

<!-- entry guide-paths 8429 -->
55. [`iv-x-d3b2c.md`](iv-x-d3b2c.md)：IV-X-D3-B2-C 报告。先读 IV878 与 IV879 的两条主定理，再读 IV880 对循环与空真的审计。代码先读 `implementations/lifecycle/HccXSafe.v` 的文件头、`Settled` 与末尾一节，再读 `implementations/lifecycle/HccXLook.v` 的 `Fits`。前置阅读是 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。

<!-- entry guide-paths 8429 -->
56. [`iv-x-e1.md`](iv-x-e1.md)：IV-X-E1 报告。先读 IV891 的证据清单与 IV913、IV915 的主定理，再读 IV909 与 IV919 的审计。代码先读 `implementations/lifecycle/HccTwoSeen.v` 的文件头与 `seen_two`，再读 `implementations/lifecycle/HccTwoSafe.v` 的 `Settled2` 与末尾一节。前置阅读是 [`iv-x-d3b2c.md`](iv-x-d3b2c.md)。

<!-- entry guide-paths 8429 -->
57. [`iv-x-final.md`](iv-x-final.md)：IV-X 总报告，引用 IV-X 时从这里开始。先读 IV921 的主定理与量化范围，再读 IV922、IV923 的前提与证据等级，最后读 IV925 的单跳与整链关系。代码只需先读 `implementations/lifecycle/HccTwoFinal.v`。

<!-- entry guide-paths 8429 -->
58. [`iv-xi.md`](iv-xi.md)：语义差分试点。先读 IV934 的关联问题与 IV935 的主定理，再读 IV940 的收益表。代码先读 `implementations/delta/DeltaSem.v` 的 `Pair` 与 `implementations/delta/DeltaTwo.v` 的 `Straight`，再读 `implementations/delta/DeltaFinal.v`。前置阅读是 [`iv-x-final.md`](iv-x-final.md) 与 [`semantic-delta.md`](semantic-delta.md)。
59. [`iv-xii-a.md`](iv-xii-a.md)：独立于安全定义的执行语义。先读四个问题与 IV949，再读 IV950 的缺口表。代码先读 `implementations/delta/DeltaDuo.v` 开头的说明与 `lead`，再读 `implementations/delta/DeltaUp.v` 的 `up_on`、`implementations/delta/DeltaBoth.v` 的 `two_on` 与 `implementations/delta/DeltaWhose.v` 的 `Carried`
60. [`iv-xii-b.md`](iv-xii-b.md)：响应执行语义。先读 IV951 的字段表与两个方向，再读 IV952 的六个位置和 IV960 的缺口。代码先读 `implementations/lifecycle/RplyPlus.v` 的 `pstep` 与 `path_up`，再读 `implementations/delta/DeltaPast.v` 的 `final_past` 与 `implementations/delta/DeltaReply.v` 的 `up_looks`
61. [`iv-xii-c.md`](iv-xii-c.md)：跨两条连接的联合执行。先读 IV961 的执行域与源码核对，再读 IV964 的三类时间事实和 IV970 的评估。代码先读 `implementations/delta/DeltaJoint.v` 的 `Prec`、`JointRel` 与 `joint_on`，再读 `implementations/delta/DeltaSent.v` 的 `DFol`、`UFol`

<!-- entry theorems-lines 3300 -->

## 具体实现验证 IV-I（IV01–IV10）

见 [`iv-v1.md`](iv-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |

<!-- entry theorems-lines 3310 -->

## 具体实现验证 IV-II-A（IV11–IV20）

见 [`iv-v2.md`](iv-v2.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ClightDet.step2_det`、`ClightDet.quiet_first_call` | 无外部事件的 Clight 步骤是确定的；到达指定调用的一条路径决定所有执行 | — |
| `KaRun.handler_runs`、`KaRun.ka_run_model` | `ngx_http_handler` 从入口运行到 `ngx_http_core_run_phases`，此时 `r->keepalive` 等于 `handler_keepalive` | 内存满足 `ReqRep`（非内部请求） |
| `KaWit.ka_run_exact` | 范围内的每组字段都有真实执行，`KaRun` 恰好是模型函数的图 | 字段在 C 类型范围内 |
| `IVNgxClose.closek_contract` | 程序侧关闭结果等于 `t_close` | 程序关系的答案符合 `handler_keepalive` |
| `IVNgxClose.accepted_rep`、`IVNgxClose.closek_total` | `c_req` 接受的请求都满足状态表示，关系在其上有答案 | — |
| `IVNgxClose.final_close` | 最终关闭标志是局部决策与之后清零的析取 | 同上 |
| `IVNgxCloseConn.ngx_conn_evidence_k`、`IVNgxCloseConn.ngx_conn_profile_k` | 连接级证据与 Profile 符合性，不再以关闭合同为前提 | 其余四个局部合同与原有环境前提 |
| `KeepLink.keepalive_close`、`KeepLink.close_contract` | 上面的程序关系取 Clight 执行 `KaRun ge`，在同一内核中得到关闭合同 | — |
| `SemKeep.prh_keeps` | `ngx_http_process_request_header` 的 VST 合同归还 `method`、`http_version`、`connection_type` | — |

<!-- entry theorems-lines 3320 -->

## 具体实现验证 IV-II-B1（IV21–IV30）

见 [`iv-v3.md`](iv-v3.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecHeadersIn.dispatch_static` | 在运行时散列表中查小写名字，得到静态表中的行 | 散列表符合建表形式并恰好保存这些行 |
| `SpecHeadersIn.run_table_exists` | 每组条件编译开关都有这样的散列表 | — |
| `IVNgxHand.unique_refines` | 不可重复头部的处理函数（M11）等于 `NgxReq.handle` 的一步 | 状态满足 `Wf` |
| `IVNgxHand.connection_refines` | Connection 处理函数等于 `BridgeConn.c_handle` 的一步 | 状态满足 `Wf` |
| `IVNgxHand.lines_refine`、`IVNgxHand.hand_contract` | 逐行处理的结果等于 `c_handle_all`，所以 `HandP` 满足头部处理合同 | 每个处理函数与查表的合同 |
| `IVNgxHand.ghand_graph`、`IVNgxHand.handp_total` | 取函数模型时关系恰好是 `t_handle` 的图；调用有答案时列表也有答案 | — |
| `SemHand.unique_call`、`SemHand.conn_call`、`SemHand.line_call` | 三个处理函数的 VST 合同给出上述合同 | — |
| `HandLink.hand_contract_c`、`HandLink.hand_total_c` | 头部处理合同，取 VST 合同；每个列表都有答案 | 其余三个处理函数的合同、散列表的内容 |
| `HandLink.conn_evidence_c`、`HandLink.conn_profile_c` | 连接级证据与 Profile 符合性，头部处理与关闭合同都来自程序一侧 | 其余三个局部合同与原有环境前提 |

<!-- entry theorems-lines 3330 -->

## 具体实现验证 IV-II-B2（IV31–IV40）

见 [`iv-v4.md`](iv-v4.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecTarget.target_total`、`SpecTarget.target_det` | 请求行解析成功时，指针标出唯一的 target | 解析函数返回 `NGX_OK` |
| `SpecTarget.target_hist`、`SpecTarget.target_delimited` | target 等于解析器在 target 状态读过的字节，恰好是两个分隔符之间的极大区间 | 同上 |
| `SpecTarget.target_caller` | 经过多次读取与缓冲区移动，结论不变 | 调用方状态机 `LStar` |
| `IVNgxTarget.target_contract`、`IVNgxTarget.target_graph` | 指针标出的 target 就是 `t_target` | 解析函数返回 `NGX_OK` |
| `IVNgxTarget.origin_uri`、`IVNgxTarget.absolute_uri`、`IVNgxTarget.target_uri_of` | origin-form 的 URI 等于 target；absolute-form 的 URI 严格短于 target；两者都是 `uri_of` 作用于 target | 对应的形式；`target_uri_of` 不含 authority-form |
| `IVNgxTarget.accepted_form`、`IVNgxTarget.accepted_target` | 被接受的请求有 target，并且不是 authority-form | `c_req` 接受 |
| `SemTarget.c_target`、`TargetLink.c_target_of` | 从 VST 后置条件的五个字段读出的 target 满足合同 | — |
| `SemTarget.c_target_total` | 返回 `NGX_OK` 的调用留下这样的 target | 从新请求的初始状态开始的调用；缓冲区不绕过地址空间末尾（`buf_ok`） |
| `IVNgxTarget.local_contracts_t`、`IVNgxTargetConn.conn_profile_t`、`TargetLink.conn_profile_ct` | 局部合同与连接级 Profile，头部处理、target 与关闭都来自程序一侧 | Host 检查与 `process_request_header` 的合同、处理函数的剩余合同、原有环境前提 |

<!-- entry theorems-lines 3340 -->

## 具体实现验证 IV-II-B3（IV41–IV50）

见 [`iv-v5.md`](iv-v5.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecHostCheck.host_seg`、`SpecHostCheck.hostp_total` | Host 的两个指针为空或标出请求行之内的一段；检查有回答 | 解析函数返回 `NGX_OK`；后者还要求被调函数有回答 |
| `IVNgxHost.host_contract`、`IVNgxHost.host_graph` | 指针区间上的检查满足 Host 合同，恰好是 `c_host_ok` 的图 | 被调函数的合同；后者还要求解析成功、被调函数有回答 |
| `IVNgxHost.host_reference` | 检查的回答等于参考读者从 method 与 target 取出的 Host 的校验结果 | 参考读者读完请求行 |
| `IVNgxHost.handler_refines` | Host 处理函数接受的恰好是 `NgxReq.handle` 接受的行 | 环境没有中止（内存、虚拟服务器） |
| `IVNgxHost.accepted_hosts`、`IVNgxHost.line_host_wins`、`IVNgxHost.header_host_else` | 被接受的请求中两处 Host 都合法，头部至多一个；请求行的 Host 优先决定服务器名 | `ngx_req` 接受；对应的 Host 存在 |
| `IVNgxHost.two_hosts` | 两处名字不同的请求被接受 | 见证 |
| `Verif_process_host.body_ngx_http_process_host` | `ngx_http_process_host` 满足六种结局的合同 | 被调函数的合同 |
| `SemHost.check_contract`、`HostLink.host_line_of`、`SemHost.host_line_total` | 从 VST 合同读出的请求行检查满足 Host 合同；解析器接受的每一行都有回答 | — |
| `SemHost.host_call`、`HostLink.hand_contract_ch` | Host 处理函数的合同，以及只剩两个处理函数前提的头部处理合同 | 后者：其余两个处理函数的合同、散列表的内容 |
| `HostLink.local_contracts_ch`、`HostLink.conn_profile_ch` | 局部合同与连接级 Profile，四个关系都来自程序一侧 | `process_request_header` 的合同、处理函数的剩余合同、原有环境前提 |

<!-- entry theorems-lines 3350 -->

## 具体实现验证 IV-II-B4（IV51–IV60）

见 [`iv-v6.md`](iv-v6.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecPrhCall.seen_spec`、`SpecPrhCall.prh_contract` | 模型在两个输入上的回答，对连接模型读取的部分相同；调用关系满足合同时，`PrhP` 在函数模型的图之内 | 输入由 `Rep` 联系；环境条件 `Env` |
| `SpecPrhCall.env_server`、`SpecPrhCall.env_connect`、`SemPrh.env_failure` | 环境条件不能省略：失败时结果可以与模型不同 | 反例与失败情形 |
| `IVNgxPrh.at_rep`、`IVNgxPrh.handed_over` | 处理函数留下的状态，给出 `process_request_header` 的模型输入 | 内存与处理函数的状态一致（`AtHeaders`） |
| `Verif_ua.body_ngx_http_process_user_agent`、`Verif_proxy.body_ngx_http_process_proxy_connection` | 两个处理函数的函数体证明 | 被调函数的合同 |
| `SemPrh.prh_call`、`PrhLink.prh_contract_c`、`PrhLink.prh_total_m` | 从 VST 合同读出的头部整理结果满足合同；连接模型的每个输入都有回答 | 后者：方法码与版本在 64 位范围内 |
| `SemPrh.last_two`、`PrhLink.hand_contract_all`、`PrhLink.hand_total_all` | 六个处理函数都从 VST 合同读出的头部处理合同；每个行列表都有回答 | 前两项中的后者：散列表的内容；最后一项：每个值不以空格结尾 |
| `PrhLink.local_contracts_all`、`PrhLink.conn_profile_all` | 五个局部合同同时实例化，以及由此得到的连接级 Profile 结论 | 散列表的内容；后者另有原有环境前提 |
| `IVNgxHapStage.nh_stage_i` | nginx 与 HAProxy 组合符合联合 Profile，nginx 的五个局部关系都在接口之后 | 五个接口、原有环境前提 |

<!-- entry theorems-lines 3360 -->

## 具体实现验证 IV-II-C1（IV61–IV70）

见 [`iv-v7.md`](iv-v7.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxObs.idec_obs`、`IVNgxObsConn.step_obs`、`IVNgxObsConn.run_obs` | 连接模型的决策、步骤与运行只依赖头部整理结果的返回值、`content_length_n` 与 `chunked` | 两个关系的回答在这三项上相同 |
| `IVNgxAgent.value_clean`、`IVNgxState.caller_lines` | 头部调用者保存的每个值不以空格结尾，也不含 NUL | 从请求行之后的初始状态出发 |
| `IVNgxState.run_at_headers`、`IVNgxState.run_prh`、`IVNgxState.run_state_rep` | 头部整理与关闭判定的输入条件由前面的阶段推出 | 处理函数与头部整理的合同 |
| `IVNgxState.joint_local`、`IVNgxState.joint_refines`、`IVNgxState.joint_idec` | 同一份状态上五个关系同时有回答；每条运行的结局等于参考决策；与三个调用者的运行合为连接模型的一次决策 | 单次调用的合同 |
| `IVNgxState.joint_exists`、`IVNgxState.joint_accepts` | 解析器接受的行有这样的运行；参考读者接受时有接受的运行 | 每个调用有回答 |
| `StateMem.plain_state`、`StateMem.conn_state`、`StateMem.ua_state`、`StateMem2.unique_state`、`StateMem2.proxy_state`、`StateMem2.host_state` | 六个处理函数在整块共享内存上的合同 | `ua_state`：值不以空格结尾；`host_state`：环境失败时返回 `NGX_ERROR` |
| `StateLine.line_to_state` | 请求行函数交给头部读取的请求，保存这一行的解析结果，Host 检查用的是同一份 | 一次解析调用读完这一行 |
| `SemLink.new_state`、`SemLink.lines_state`、`SemLink.first_value`、`SemLink.prh_to_close` | 阶段之间传递的字段，从合同的前后置条件读出 | — |
| `StateLink.joint_refines_c`、`StateLink.joint_exists_c` | 联合精化与联合存在性，取程序的关系 | 散列表的内容；后者另需字节与长度条件、每个值不以空格结尾 |

<!-- entry theorems-lines 3370 -->

## 具体实现验证 IV-II-C2-A（IV71–IV80）

见 [`iv-v8.md`](iv-v8.md)。前六行所在的文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxSemRun.run_is_fun`、`IVNgxSemRun.run_exists` | 一个请求的联合运行等于函数 `sem_fun` 的值；解析器接受的每一行都有运行 | 单次调用的合同 `Calls`；后者另需每次调用有回答、配置有值 |
| `IVNgxSemObs.obs_state`、`IVNgxSemObs.accepted_request` | 观察是请求行与头部行的函数；被接受的请求满足 Host、正文分界、CONNECT、TRACE 的条件 | 单次调用的合同 |
| `IVNgxSemRun.run_det`、`IVNgxSemObs.result_det` | 两次 `JRun` 的观察相同，与服务器名的长度无关；不是 `WRun` 在任意流上的确定性 | 查找虚拟服务器只能成功，`allow_connect` 的值唯一；请求行、头部行、正文与剩余字节相同；单次调用的合同 |
| `IVNgxReqState.jrun_mono`、`IVNgxSemObs.connect_configured` | 更窄的配置或服务器名规则只减少运行；同一个 CONNECT 请求，默认配置下总以 405 拒绝，打开 `allow_connect` 后总被接受 | 后者：函数模型上的例子 |
| `IVNgxSemObs.wire_example` | 一个带正文的请求从字节流运行到接受，后面留有下一个请求的字节 | 函数模型上的例子 |
| `SemLink.calls_c`、`SemLink.run_is_fun_c`、`SemLink.obs_state_c`、`SemLink.run_exists_c` | 上述定理取从 VST 合同与 Clight 执行读出的关系 | 散列表的内容；最后一项另需字节与长度条件、每个值不以空格结尾 |
| `IVNgxState.target_of_calls`、`IVNgxState.wire_idec`、`StateLink.wire_idec_c` | `WRun` 的结局 `RsAcc` 是连接模型的决策，也是参考解析器的回答 | 默认配置；单次调用的合同；`bytes_ok w` 且 `blen w ≤ MAXOFF - 9`；不含 HTTP/0.9 |

<!-- entry theorems-lines 3380 -->

## 具体实现验证 IV-II-C2-B（IV81–IV90）

见 [`iv-v9.md`](iv-v9.md)。这些文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxCallerRun.caller_refines`、`SemCaller.caller_refines_c` | 调用者的每次完整运行都对应同一条流上的一次 `WRun`，结局与程序状态一致 | 没有被外部打断，不是格式错误的 chunked 正文；字节流；被接受的行有 target。后者另需散列表的内容 |
| `IVNgxCallerRun.line_continuity`、`IVNgxCallerRun.lobs_continuity`、`IVNgxCallerRun.host_continuity`、`IVNgxCallerRun.target_continuity` | 任意多次读取与移动之后，请求的指针指向流中同样的字节 | 请求从缓冲区起点开始 |
| `IVNgxCallerRun.caller_order` | 调用顺序只有一种，每个已保存的头部行恰好一次 | — |
| `IVNgxCallerRun.prh_input`、`IVNgxCallerRun.body_source`、`IVNgxCallerRun.close_source` | 头部整理、正文与关闭判定的输入是流与头部行的函数 | 处理函数、查表与关闭判定的合同 |
| `IVNgxCallerRun.head_cases`、`IVNgxCallerRun.caller_progress` | 解析器的回答没有遗漏；没有结束的调用者总有下一步，或在等待正文 | 后者：下一个被调函数有回答 |
| `SemCaller.line_steps`、`SemCaller.head_steps` | 请求行与头部循环的 VST 合同的每次运行都是调用者的运行 | 新请求；处理函数的回答；`allow_underscores` 关闭、`ignore_invalid_headers` 打开 |

<!-- entry theorems-lines 3390 -->

## 具体实现验证 IV-II-FINAL（IV-F20–IV-F27）

见 [`iv-final.md`](iv-final.md)。这些文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxCallerRun.cut_where`、`IVNgxCallerRun.done_outcome` | 没有结局的结束只发生在 `may_cut` 允许的位置；`Done` 恰好是正常完成与协议拒绝，格式错误的 chunked 正文除外 | — |
| `IVNgxCallerRun.cut_line_waits` | 因读取失败或缓冲区上限在请求行中结束时，解析器在全部已读字节上没有回答 | 还没有调用任何函数 |
| `SemCaller.line_sure`、`SemCaller.head_sure`、`SemCaller.empty_not_cut` | 合同中正常完成、交接或拒绝的请求，不会被记成没有结局的结束 | 请求行或头部循环的 VST 合同 |
| `SemCaller.loop_order` | 每个保存的行在自己的一轮处理；结束循环的一轮是最后一轮；头部整理至多调用一次，在最后一轮 | 只有头部循环的合同 |
| `SemCaller.handled_lines` | 全部头部行依次经过处理函数，有拒绝时循环在拒绝处结束 | 处理函数的回答 `Handled` |
| `SemCaller.contracts_refine` | 请求行与头部循环的合同的运行合为一次调用者运行；`Done` 时有结局一致的 `WRun` | 两个合同的连接 `HRel`；`Handled`；散列表的内容；`allow_underscores` 关闭、`ignore_invalid_headers` 打开 |

<!-- entry theorems-lines 3400 -->

## 具体实现验证 IV-III-A（IV91–IV100）

见 [`iv-hap-v1.md`](iv-hap-v1.md)。前五行的文件不加载 fv-http 的任何其他部分。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_clen.clen_post_ret`、`HapClen.clen_ret_ok`、`HapClen.clen_scan_shape`、`HapClen.clen_ret_det` | `http_parse_cont_len_header` 接受的值是空白、一个不超过 64 位且没有前导零的十进制数、空白；写出的长度就是这个数；返回码唯一，成功时长度与数字串也唯一 | 值的长度至少为 1；`http_harden` 为 1；部分正确性 |
| `Verif_line.line_post_ret`、`HapChunk.size_ret_ok`、`HapChunk.size_line_own` | size 行的返回值是这一行的长度，大小小于 2^52，结果只由这一行决定 | 连续内存；部分正确性 |
| `HapObs.hrun_account`、`HapObs.hrun_done` | 收到的字节按顺序消费或仍在缓冲区；结束的请求由头部段与三种正文之一组成 | 后者：头部与 trailer 阶段满足 `StagesOk` |
| `HapObs.hrun_result` | 同一字节流上两次结束的运行消费与交出的都相同，与到达方式和每次交出的大小无关 | `StagesOk` |
| `HapObs.hrun_err_final`、`HapObs.stage_err_keeps`、`HapObs.hrun_streamed`、`HapWit.wit_err` | 出错之后没有下一步，已交给流的内容不收回；正文出错时流可以已经开始 | — |
| `HapCandFns.size_line_cand`、`HapCandFns.clen_call_cand` | 实现语义的两个函数就是手写模型的 `chunk_line` 与 `cl_parse` | — |
| `IVHapCand.cand_ok`、`IVHapCand.run_hap_req`、`IVHapCand.cand_witness` | 手写模型的头部与 trailer 阶段满足 `StagesOk`；其上每次结束的运行都是 `hap_req` 的一次接受，各部分与剩余字节相同；有这样的运行 | C 的头部与 trailer 阶段就是这两个读法，没有证明（H8f、H8k3） |

<!-- entry theorems-lines 3500 -->

## 具体实现验证 IV-III-B1（IV101–IV110）

见 [`iv-hap-v2.md`](iv-hap-v2.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。`mcfg_ok` 是关于字段值解析函数的三条性质（H8k1）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MachStage.mach_ok` | `h1_headers_to_hdr_list` 的标签机，读成头部阶段与 trailer 阶段，满足 `StagesOk`；头部之后的检查可以是任意函数 | `mcfg_ok` |
| `MachStage.mach_total`、`MachStage.mach_fun` | 每个缓冲区恰好有一个结果：完成、等待或错误 | 前者：`mcfg_ok`。不是 C 函数终止 |
| `MachStage.body_head` | 从 `http_msg_rqbefore` 开始，C 代码到达标签机的结局 `f` 所描述的 `return`；阶段结果是 `f` 的投影，后处理（H8f）不在结论内；返回时的缓冲区见 `MachBuf.body_fields` | H8e 的前提；`mcfg_ok`；全新的调用 |
| `MachObs.mach_result`、`MachObs.mach_finished` | `HapObs` 关于结束的运行的定理在这两个阶段上成立 | `mcfg_ok` |
| `MachWit.wit_cfg`、`MachWit.mach_run` | 前提可以同时成立；分三段到达的带 trailer 的 chunked 请求有结束的运行 | 语义实例的见证：字段值解析与后处理都是为见证写的，不是 C 函数 |
| `HapObs.hstage_progress`、`HapObs.hstage_kind` | 没有结束也没有出错时有下一次调用；等待、出错、继续三者互斥 | `StageTotal`；`StageFun` |
| `HapWit.mute_ok`、`HapWit.mute_empty` | 从不给出结果的阶段也满足 `StagesOk`，所以覆盖性要单独证明 | — |

<!-- entry theorems-lines 3510 -->

## 具体实现验证 IV-III-B2（IV111–IV120）

见 [`iv-hap-v3.md`](iv-hap-v3.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_data.body_parse_msg_data` | `h1_parse_msg_data` 的一次调用是 `HStage` 的有限步；写回的状态与剩余长度是这几步的，`body_len` 是累计长度模 2^64。成功时返回的字节数与交付的正文也是这几步的；错误时返回 0，真实交付不作承诺；缓冲区上限时返回 0，正文不变 | 六个被调函数的规范（H8k8）；请求的定长或 chunked 正文；部分正确性 |
| `Verif_chunks.body_parse_msg_chunks`、`Verif_chunk.body_parse_chunk` | 多个 chunk、单个 chunk 的同样结论 | 同上 |
| `Verif_size.body_parse_chunk_size`、`Verif_buf.body_crlf` | 在可以回绕的缓冲区上，size 行与 CRLF 的返回值满足 `SizeRet`、`CrlfRet` | 前者：`b_slow_realign_ofs` 的规范 |
| `HapBodyObs.run_ready`、`HapBodyObs.run_fits`、`BodyObs.data_pre` | 正文合同对请求的要求由此前的运行推出 | `StagesOk`、`HeadFit` |
| `BodyObs.data_run`、`BodyObs.data_done` | 调用之后仍是同一请求的运行，字节账目与不变式保持，错误是最终的；读完时交付的内容就是正文 | 同上 |
| `MachObs.mach_fit`、`MachObs.mach_ready` | 头部标签机不会同时留下定长与 chunked 标志，数值放得进 C 的字段 | `mcfg_ok`（H8k1） |
| `BodyObs.ends_ok`、`BodyObs.ends_err`、`BodyObs.ends_limit` | 三种结束各有实例 | 语义实例，头部阶段是为见证写的 |

<!-- entry theorems-lines 3520 -->

## 具体实现验证 IV-III-C1（IV121–IV130）

见 [`iv-hap-v4.md`](iv-hap-v4.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MachBuf.head_return`、`MachBuf.body_fields` | 首次头部调用返回时，C 的缓冲区就是标签机的缓冲区；完成时，顺着 C 的指针读到的字段就是阶段结果的，调用者提供了起始行结构时起始行也是 | H8e 的前提；`mcfg_ok`；请求的首次调用；等待与错误时只有缓冲区内容 |
| `HapInc.inc_account`、`HapIncObs.inc_run`、`HapIncObs.inc_done_history` | 头部分多次调用读完的请求，是 `HapRun` 从完成时的缓冲区开始的一次运行；缓冲区与输入一样长，从保存的位置起相同 | `IncOk` |
| `MachInc.mach_inc_ok` | 标签机的首次调用、等待、恢复与重新解析满足 `IncOk`；完成的调用是对当前缓冲区的完整解析 | `mcfg_ok`；C 的恢复路径就是 `mcall`（H8k5） |
| `MachCatch.mach_quiet_ok`、`MachCatch.mach_catchup`、`MachCatch.mach_wait_not_done` | 等待前没有改写时，恢复调用完成当且仅当一次调用完成，结果相同 | 同上；`Quiet` |
| `HapIncObs.quiet_result` | 这样的两个结束的请求，结果与到达方式无关 | `IncOk`、`QuietOk`；`Quiet` |
| `MachCatch.mcall_total`、`MachCatch.mcall_fun` | 每次调用恰好有一个结果 | `mcfg_ok`；状态与缓冲区满足 `minvar`。不是 C 函数终止 |
| `MachCnt.HW_cnt`、`MachCatch.mcall_cnt` | 结果不依赖所有请求共用的加固计数器 | `mcfg_ok`、`ccs_cnt`（H8k1） |
| `MachIncWit.delayed`、`MachIncWit.not_prompt` | 一次调用拒绝时，恢复调用可以仍在等待 | 语义实例的见证 |
| `MachIncWit.conn_twice`、`MachIncWit.rewritten` | Connection 的改写不是幂等的；分段到达时交付的字段值可以与一次到达时不同 | 见证；Connection 解析是手工转写 |

<!-- entry theorems-lines 3530 -->

## 具体实现验证 IV-III-C2（IV131–IV140）

见 [`iv-hap-v5.md`](iv-hap-v5.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapDemuxSem.demux_sem` | 调用者的任意有限运行，都有一个只用收到的字节陈述的请求结果与它一致 | `IncOk`、撤销规则；调用者的定义从 C 代码读出（H8k4） |
| `HapDemuxSem.demux_done` | 报告完成的请求由头部段与正文组成，之后的字节留在缓冲区 | 同上；头部段按完成时的缓冲区陈述 |
| `HapDemuxSem.call_next`、`HapDemuxSem.call_decr` | 处在调用中的状态总有一个正常的下一步，且最多五步返回；不排除同一状态也允许资源退出 | 另需 `HeadFit`、阶段调用有结果。不是 C 函数终止 |
| `HapDemuxSem.step_ground` | 调用中的每一步由状态或阶段的回答决定，除了六种抽象退出（空间不足、无法创建 stream） | 没有前提 |
| `HapDemuxSem.end_cause`、`HapDemuxSem.end_final` | 完成、拒绝、资源限制、环境中断、无法创建 stream 各有原因，并且是最终的 | 前者没有前提；后者同 `demux_sem` |
| `HapDemuxSem.demux_same` | 等待时没有改写、没有撤销的两次完成的运行，收到的字节相容时，起始行、字段、标志、正文、trailer 相同；不含剩余字节 | `IncOk`、`QuietOk` |
| `DemuxObs.demux_body_pre`、`DemuxObs.demux_body_step` | 运行到正文时 C 合同的前置条件成立，合同的三种结束各是调用者的一步 | H8k8；调用前的内存 `Holds`、`clean`，以及缓冲区已满的两个条件 `FULL`、`WAIT`（H8k4） |
| `MachDemux.mach_demux`、`MachDemux.mach_comes_back` | 以上结论在标签机上成立 | `mcfg_ok`（H8k1）；恢复调用另需 H8k5 |
| `MachDemux.call_fresh` | 从起点开始的头部调用是对缓冲区的一次完整解析 | `mcfg_ok` |
| `MachDemux.run_ok`、`MachDemux.run_refused`、`MachDemux.run_limited`、`MachDemux.run_cut`、`MachDemux.run_no_stream`、`MachDemux.run_undone` | 完整运行、其余四种结束、撤销后重新解析，各有实例 | 语义实例的见证 |

<!-- entry theorems-lines 3540 -->

## 具体实现验证 IV-III-FINAL（IV141–IV150）

见 [`iv-hap-final.md`](iv-hap-final.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFinal.reports_history` | 解析完成的请求所在的缓冲区，由哪些接收、等待与撤销得到（`HPoint`）；相同后缀的起点由这段历史决定 | `IncOk`、撤销规则；调用者的定义（H8k4） |
| `HapFinal.reports_returned`、`HapFinal.quiet_returned` | 有运行解析完成一个请求，当且仅当有运行带着它返回。这里比较的是存在的运行，不是说手上这次运行一定返回 | 同上 |
| `HapFinal.reports_buffer`、`HapFinal.reports_rest` | 解析完成的请求从一个与输入等长的缓冲区读出，从某个位置起两者相同；消息的结尾不早于该位置时，剩余字节就是输入的末尾 | `IncOk`、撤销规则；调用者的定义（H8k4） |
| `HapFinal.quiet_exact` | 没有改写与撤销时，输入就是头部段、正文、剩余字节依次相接 | 另需 `QuietOk` |
| `HapFinal.quiet_same` | 这样的两次运行，输入相容时请求相同，并停在同一个字节 | 同上；两次都完成 |
| `MachFinal.mach_reports`、`MachFinal.mach_history`、`MachFinal.mach_returned`、`MachFinal.mach_quiet_exact`、`MachFinal.mach_quiet_same` | 以上结论在标签机上成立 | `mcfg_ok`（H8k1）；恢复调用另需 H8k5 |
| `MachFinal.in_one`、`MachFinal.in_pieces` | 同一个 chunked 请求一次与分三次到达，结果相同 | 语义实例的见证 |
| `MachFinal.reported_not_returned` | 解析已完成，但这次调用因无法创建 stream 而没有成功返回 | 语义实例的见证 |
| `MachFinal.counted`、`MachFinal.no_body`、`MachFinal.body_refused`、`MachFinal.trailer_refused`、`MachFinal.body_limited` | 定长与无正文的请求，正文与 trailer 的拒绝，正文的资源限制 | 语义实例的见证 |

<!-- entry theorems-lines 3550 -->

## 具体实现验证 IV-V-A（IV161–IV170）

见 [`iv-v-a.md`](iv-v-a.md)。文件在 `implementations/interfaces/`，由 `scripts/check-iv-clients.sh` 编译，不加载 fv-http。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVConsume.ngx_consumes` | nginx 接受带头部的请求后，剩余字节严格短于输入 | 没有前提；HTTP/0.9 见 `ngx_line09` |
| `IVConsume.hap_consumes`、`IVConsume.hap_quiet_consumes` | HAProxy 解析完成的请求同样如此，含改写与撤销 | `IncOk`；前者另需撤销规则 |
| `IVSettled.hstar_hrun`、`IVSettled.body_fun` | 头部行、头部段的结尾、三种正文的内容与结尾，都是字节流的函数 | 头部段读完；正文读完 |
| `IVSettled.accepted_reading`、`IVSettled.reading_fun` | 每个接受的请求就是它的字节流的读法 `Reading`，读法至多一个 | 单次调用的合同 `Calls`；延长后的流仍由字节组成 |
| `IVSettled.ngx_settled` | 相容输入上的两次接受，观察与正文相同，停在同一个字节 | `Calls` |
| `IVSettled.ngx_settled_models` | 函数模型上，对每个固定的配置成立 | 头部处理函数的表 `RunTable` |

<!-- entry theorems-lines 3560 -->

## 具体实现验证 IV-V-B（IV171–IV180）

见 [`iv-v-b.md`](iv-v-b.md)。`SpecUpstream` 在 `implementations/nginx/model/`，不加载 fv-http；`Verif_pcr_writer` 在 `ngx_http_proxy_create_request-proof` 单元中。不修改 IV 1.0 的定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_pcr_writer.body_pcr_writer` | 函数返回 `NGX_OK` 时，`u->request_bufs` 处的缓冲区链是组装好的请求：头部，后接请求体的各个缓冲区 | `body_pcr` 的前提；调用者拥有请求体的字节，每个在 [0,255] 内，数据从 `start` 开始 |
| `Verif_pcr_writer.req_chain_bytes`、`Verif_pcr_writer.bytes_at_exact` | 链中每个数都在 [0,255] 内；范围内的列表由内存表示唯一确定 | 头部的范围由 `body_pcr` 的前提推出，请求体的是合同前提 |
| `Verif_pcr_writer.reinit_data` | 重试时把 `pos` 设回 `start`，得到原来的缓冲区 | 数据从 `start` 开始 |
| `SpecUpstream.w1`、`SpecUpstream.w1_bounds` | 连接上的字节是完整请求首尾相接，每段非空，最后至多一个没有写完；写成区间 | `Sends`（MI3-P1）；组装结果来自成功的组装 |
| `SpecUpstream.w1_all` | 区间恰好覆盖整条流 | 同上；每次尝试都写完 |
| `SpecUpstream.ustar_sends` | 从源码读出的发送机器，每条连接都满足 MI3-P1 | 机器与 C 一致靠人工审查 |
| `SpecUpstream.next_needed`、`SpecUpstream.length_free` | 去掉 MI3-P1 的第三部分，分段不成立；分段不涉及声明长度 | 见证 |

<!-- entry theorems-lines 3565 -->

## 具体实现验证 IV-VI-A（IV181–IV190）

见 [`iv-vi-a.md`](iv-vi-a.md)。文件在 `implementations/conformance/`，实现语义与 HF 都不加载它。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxHF.enc_dec` | 接受的请求的每一部分，C 的整数与 HF 的字节互相转换没有损失 | 单次调用的合同 `Calls`；输入短于约 2^63 字节 |
| `NgxHF.request_same`、`NgxHF.control_same`、`NgxHF.fields_same`、`NgxHF.body_same` | HF 读出 `q` 且 nginx 接受时，方法、target、版本、正文、保留的字段经空白规范化后（名、值、次序）与 `q` 相同，剩余字节相同 | 同上；HF 的 Profile 在 `Reader` 中 |
| `NgxHF.message_same` | RFC 9110 §6 的抽象消息对应：控制数据（目标 URI 由 HF 的 `target_of` 重建）、版本、正文、保留的字段名上的值 | 同上 |
| `NgxHF.plain_same`、`NgxHF.first_same` | 是同一个 HF 请求，在每个服务器环境中是同一个消息 | 同上；没有 trailer，字段名只含字母、数字与连字符；后者限于第一个子域与 `strict` |
| `NgxHF.client_means` | 客户端为一个 URI 发出的请求，nginx 得到的消息就是客户端的意思 | `Calls`；`Sends`、`ser_ok` |
| `HapHF.hap_same`、`HapHF.hap_message`、`HapHF.hap_plain_same`、`HapHF.hap_client_means` | HAProxy 的对应结论，字段限于它不改写的 | `HeadReads`（对标签机已证，IV-VII-A）；`IncOk`、`QuietOk`；没有改写与撤销，没有 Transfer-Encoding，恰好一个 Host，不是 CONNECT；头部不超过 2^31 - 1 字节 |
| `NgxHFWitness.get_witness`、`NgxHFWitness.post_witness`、`HapHFWitness.get_witness`、`HapHFWitness.post_witness` | 前提同时成立的具体请求 | 模型内的见证；HAProxy 的头部阶段取参考模型 |
| `NgxHFWitness.drops_name`、`NgxHFWitness.keeps_tab`、`NgxHFWitness.accepts_more` | 字段名的限制与去掉空白都不能省；有 nginx 接受而 `Req` 读不出的输入 | 见证 |

<!-- entry theorems-lines 3566 -->

## 具体实现验证 IV-VI-B（IV191–IV200）

见 [`iv-vi-b.md`](iv-vi-b.md)。文件在 `implementations/lifecycle/`，别的文件都不加载它。不修改任何冻结定义，不添加事件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxLife.step_reads`、`NgxLife.scan_in`、`NgxLife.scan_mono` | 每一步只在末尾追加已收到的字节；`b->pos` 在流中的位置不越界、不后退 | 无 |
| `NgxLife.accept_parts` | 接受时，收到的字节是头部段、正文、后续字节；后续字节是下一个请求的开头 | 无 |
| `NgxLife.handed_at`、`NgxLife.accepted_handed`、`NgxLife.handed_body` | 处理程序在正文之前被调用；接受的请求都交给过它 | 无 |
| `NgxLife.refused_no_end` | 其他结局没有结束位置，也没有下一步 | 无 |
| `HapLife.step_deletes`、`HapLife.deleted`、`HapLife.deleted_used` | 收到的等于删除的加缓冲区里的；两次调用之间，删除的等于各阶段用掉的 | `IncOk` 与撤销条件；后者限于请求进行中或已读完 |
| `HapLife.owned_history`、`HapLife.past_content`、`HapLife.owned` | 收到的字节是用掉的后接未使用的；改写范围 `m` 来自等待与撤销的历史 | 同上；从 `m` 起与原始输入相同 |
| `HapLife.deleted_history`、`HapLife.deleted_quiet` | 留在缓冲区里的就是原始输入去掉前 `n` 个字节；没有改写时，删除的就是用掉的，内容相同 | 调用之外、离开头部之后；前者限于 `m <= n` |
| `HapLife.refuse_keeps`、`HapLife.complete_keeps`、`HapLife.peer_end_keeps` | 拒绝不删除字节；读完之后只删除已用的；对端关闭不改变字节 | 无，或 `IncOk` |
| `HapLife.complete_first`、`HapLife.stream_created` | 读完发生在调用返回之前；流只在返回时创建 | 无 |
| `LifeHS.ngx_sim`、`LifeHS.ngx_reach`、`LifeHS.hap_reach` | 调用者的步骤或状态是 HS 的执行 | 接受时 HS 的读关系也读出同一末尾 |
| `LifeHS.ngx_client` | 首个请求读取完成时，恰好一次提交，区间是客户端的请求，满足 `ProcOrigin` | `Calls`；`ser_ok`；输入短于约 2^63 字节 |
| `LifeHS.hap_client` | HAProxy 的对应结论 | 另需 `HeadReads`（对标签机已证，IV-VII-A）；没有改写与撤销，没有 Transfer-Encoding，不是 CONNECT |
| `LifeWit.handed_not_read`、`LifeWit.stream_before_body`、`LifeWit.complete_no_stream`、`LifeWit.refused_buffer` | 上述事件确实会分开 | 模型内的见证 |
| `LifeWit.ngx_committed`、`LifeWit.hap_committed` | 客户端定理的前提同时成立 | 同上；HAProxy 的头部阶段取参考模型 |

<!-- entry theorems-lines 3567 -->

## 具体实现验证 IV-VI-C（IV201–IV210）

见 [`iv-vi-c.md`](iv-vi-c.md)。文件在 `implementations/lifecycle/`。不修改任何冻结定义，不添加步骤。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxReuse.keep_handed`、`NgxReuse.keep_ends` | 决定保持连接的请求都交给过处理程序；它结束时不一定被接受 | 无 |
| `NgxReuse.reuse_input`、`NgxReuse.two_runs` | 第二个请求的输入是连接的字节去掉第一个请求；两个都是单请求的运行 | `Reuse`（没有证明） |
| `HapReuse.next_input`、`HapReuse.next_input_quiet` | HAProxy 的同一结论，前者写明改写范围 | `IncOk` 与撤销条件；第二次运行从剩下的缓冲区开始 |
| `ConnHS.own_writes`、`ConnHS.two_sources` | 每个提交区间恰好是一次写入时 `ProcOrigin` 成立；两次提交的来源不同 | 写入不为空 |
| `ConnHS.reuse_silent` | 复用在 HS 中没有动作 | `Reuse`；映射的结果 |
| `ConnHS.ngx_two` | 两个请求的内容、消费位置、两次提交与 `ProcOrigin` | `Reuse`、`Calls`；`ser_ok`；输入短于约 2^63 字节 |
| `ConnHS.hap_two`、`ConnHS.hap_two_stream` | HAProxy 的对应结论；后者由总输入推出第二次输入的内容 | `HReuse`、`HeadReads`、`QuietOk`；没有改写与撤销，没有 Transfer-Encoding，不是 CONNECT；两个请求都完整收到。去掉 `HReuse` 的版本见 IV-VII-A |
| `ConnWit.two_requests`、`ConnWit.kept_unfinished` | 前提同时成立的两个请求；决定保持但没有下一个请求的运行 | 模型内的见证；HAProxy 的头部阶段取参考模型 |

<!-- entry theorems-lines 3568 -->

## 具体实现验证 IV-VI-D1（IV211–IV220）

见 [`iv-vi-d1.md`](iv-vi-d1.md)。文件在 `implementations/lifecycle/`。不修改任何冻结定义，不添加步骤。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxEntry.sim_step`、`NgxEntry.entry_refines` | 从 `b->pos` 处开始的请求，逐步对应从缓冲区开头开始的请求 | 新请求的字段是初值 |
| `NgxEntry.srel_got` | 已读的字节只差前面的 `K` | 无 |
| `NgxEntry.shows_same`、`NgxEntry.entry_shows` | 结束时显示的结果相同 | 流由 0 到 255 的字节组成 |
| `NgxEntry.entry_line` | C 合同给出的请求行循环是这样的运行；结果码、版本与停止的字节相同 | `run_headers_stream` 形式的步骤 |
| `NgxEntry.srv_unread` | 调用者语义中，换一个 `headers_in.server` 的初值仍有对应的运行；不涉及 C 程序实际读哪些内存 | 无 |
| `NgxEntry.two_in`、`ConnHS.ngx_two_in` | 两个请求的结论，复用条件较弱 | `ReuseIn`（没有证明）；后者另需 `Calls`、`ser_ok`、`Short` |
| `ConnWit.two_inside` | 满足 `ReuseIn` 而不满足 `Reuse` 的两个请求 | 模型内的见证 |

<!-- entry theorems-lines 3569 -->

## 具体实现验证 IV-VI-D2（IV221–IV230）

见 [`iv-vi-d2.md`](iv-vi-d2.md)。C 证明在 `implementations/nginx/proofs/ngx_http_create_request-proof/`，接回两个请求的部分在 `implementations/lifecycle/NgxInit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `CreateRun.create_request_init`、`CreateRun.init_model` | `ngx_http_create_request` 返回 `NULL`，或返回一个字段为 `SpecRequestInit.new_request` 的请求 | `InitRun.Unit`、`ReqMem.Alloc`、`CreateRun.Entry`；固定的版本、配置与 ABI；调用已返回 |
| `InitWit.wit_run`、`InitWit.init_run_exact` | 确有一次执行返回请求；在这个程序上记录恰好是 `new_request` | 模型分配器 |
| `ClightExec.run_returns` | 解释器算出的执行是 CompCert 语义中的执行 | 没有 `switch`、`goto` 与内存中的局部变量 |
| `Verif_process_line_new.line_inv_new` | 新请求在任意偏移满足请求行循环的不变式 | `LineInit`；缓冲区、连接与事件的条件 |
| `NgxInit.init_fresh`、`NgxInit.reuse_init` | 初始字段满足 `Fresh`；由此得到 `ReuseIn` | `InitRep`、`IR_model`；剩余字节的交接、正常完成与保持连接仍是前提 |
| `NgxInit.two_init`、`ConnHS.ngx_two_init` | 两个请求的结论，字段来自 C 函数 | 同上；后者另需 `Calls`、`ser_ok`、`Short` |

<!-- entry theorems-lines 3570 -->

## 具体实现验证 IV-VI-D3（IV231–IV240）

见 [`iv-vi-d3.md`](iv-vi-d3.md)。C 证明在 `implementations/nginx/proofs/ngx_http_create_request-proof/`，接回两个请求的部分在 `implementations/lifecycle/NgxHand.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Handoff.keep_handoff` | `ngx_http_set_keepalive` 返回时，本次执行调用了 `ngx_http_close_connection` 且以它返回时的内存结束，或下一次解析读到恰好没有消费的字节与 `new_request` 的字段 | `InitRun.Unit`、`ReqMem.Alloc`、`KeepRun.Callees`、`Handoff.KeepEntry`；固定的版本、配置与 ABI；调用已返回 |
| `Handoff.hand_model` | 同一结论写成记录 `SpecHandoff.handed` | 已在 `HandRun` 中 |
| `KeepRun.pick_own`、`KeepRun.pick_large` | 普通缓冲区与大缓冲区路径都让新请求找到同一个缓冲区 | 各自的入口条件 |
| `CreateRun.create_runs` | `ngx_http_create_request` 返回的请求以选定的缓冲区为 `header_in`，调用者的其他区域不变 | `Unit`、`Alloc`、`Entry`、`Src` |
| `HandWit.hand_paths`、`HandWit.hand_run` | 两条路径各有一次执行，不经过 `ngx_http_close_connection` | 模型分配器与空的外部函数 |
| `NgxHand.hand_reuse`、`NgxHand.hand_whole` | 由交接得到 `ReuseInit`；前面的字节是同一个缓冲区中已消费的部分 | `HR_model`、`HandInit`（含 `Left`） |
| `NgxHand.two_hand`、`ConnHS.ngx_two_hand` | 两个请求的结论，初始字段与剩余字节都来自 C 函数 | `IR_model`、`HR_model`、`TwoHand`；后者另需 `Calls`、`ser_ok`、`Short` |

<!-- entry theorems-lines 3571 -->

## 具体实现验证 IV-VI-D4（IV241–IV250）

见 [`iv-vi-d4.md`](iv-vi-d4.md)。C 证明与 IV-VI-D3 在同一个单元，接回两个请求的部分在 `implementations/lifecycle/NgxBody.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `BodyEnd.body_handoff` | 正文在 `header_in` 中时，`skipn k w_keep = skipn (h + Z.to_nat cl) w_parse` | `InitRun.Unit`、`ReqMem.Alloc`、`BodyRun.BodyFns`、`BodyEnd.BodyEntry`、`BodyEnd.Held`、`Handoff.KeepEntry`；调用已返回 |
| `BodyEnd.copy_handoff` | 正文在独立缓冲区中时，保持连接看到 `header_in` 的未读字节接上多读的字节 | `CopyRun.CopyFns`、`BodyEnd.CopyEntry` 代替 `BodyFns`、`BodyEntry`；返回值为 0 |
| `BodyEnd.body_next`、`BodyEnd.copy_next` | 接上 IV-VI-D3，直到下一次解析的入口；或者本次执行调用了 `ngx_http_close_connection` | 另加 `KeepRun.Callees` |
| `BodyEnd.unread_det` | 未读字节由内存唯一决定，可以比较不同的缓冲区 | — |
| `BodyWit.kept_run`、`BodyWit.copied_runs` | 正文 `abc` 的一次执行，三条复制路径的执行 | 模型分配器、逐字节的 `memcpy` 与空的外部函数 |
| `NgxBody.close_pos` | 非分块请求的结束位置是空行之后再加正文长度 | 调用者语义的运行 |
| `NgxBody.body_left` | 由两份合同推出 `NgxHand.Left` | `BR_model`、`CR_model`；`InPlace` 或 `Copied` |
| `NgxBody.two_body`、`ConnHS.ngx_two_body` | 两个请求的结论，不再以 `Left` 为前提 | `IR_model`、`BR_model`、`CR_model`、`TwoBody`；后者另需 `Calls`、`ser_ok`、`Short` |

<!-- entry theorems-lines 3572 -->

## 具体实现验证 IV-VI-D5（IV251–IV260）

见 [`iv-vi-d5.md`](iv-vi-d5.md)。定理分在四处：`implementations/nginx/e2e/SemEntry.v`、`ngx_http_create_request-proof` 与 `ngx_http_process_request_line-proof` 两个单元、`implementations/lifecycle/NgxExit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NextBuf.keep_buffer` | `ngx_http_set_keepalive` 返回后，缓冲区从 `start` 到 `last` 的字节、`pos` 与 `end` 不变；或者本次执行调用了 `ngx_http_close_connection` | `InitRun.Unit`、`ReqMem.Alloc`、`KeepRun.Callees`、`KeepBuf`；连接自己的缓冲区；调用已返回 |
| `Verif_process_line_new.line_inv_next` | 请求行循环的不变式在前一个请求结束处成立，输入是没有消费的字节 | `nextbuf_ok`、`AtEntry` |
| `SemEntry.line_exit_at` | 从任意起点，请求行循环的合同给出调用者的运行、`HeldLine` 与缓冲区对应 | `line_inv`、请求行循环的执行记录 |
| `SemEntry.buf_hrel`、`SemEntry.head_exit` | 头部循环的入口关系由请求行出口推出；空行处的字节与内存相同 | `SameReq`；头部循环的执行记录 |
| `SemEntry.entry_to_exit` | 以上合并，从请求行入口到空行 | 同上，新请求 `Fresh` |
| `NgxExit.prh_exit`、`SemEntry.entry_to_close` | 经过 `ngx_http_process_request_header` 的成功返回，到达正文入口 | `PCall` 的答案为 `NGX_OK`；正文入口的 `content_length_n` 等于该答案 |
| `NgxExit.exit_in_place`、`NgxExit.exit_ends` | 推出 `InPlace`：存在一条不再读取的完成运行，正文之后是下一个请求 | `kept_ok`、`kept_in`、`ExitAt` |
| `NgxExit.request_next` | 任意起点的请求对应单请求运行，下一个请求以同样形式开始 | 同上，`Fresh`、`InitRep` |
| `NgxExit.two_exit`、`ConnHS.ngx_two_exit` | 两个请求的条件性结论，不再以 `InPlace` 为前提；第一个请求从缓冲区开头开始 | `IR_model`、`BR_model`、`BR_in`、`TwoExit`；后者另需 `Calls`、`ser_ok`、`Short` |
| `BodyWit.buf_run`、`ExitWit.joined` | 起点 26、正文 `abc`、下一个请求起点 74 的见证；下一个请求没有读完，不是两个完整请求的 C 执行 | 模型程序；模型的调用关系 |

<!-- entry theorems-lines 3573 -->

## 具体实现验证 IV-VI-D6（IV261–IV270）

见 [`iv-vi-d.md`](iv-vi-d.md)。定理在 `implementations/lifecycle/` 的 `NgxTwo.v`、`NgxTwoHS.v` 与 `TwoWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoHS.ngx_two_requests` | 对每个给定的双请求执行，两个请求按 `Corresponds` 与客户端写出的对应（只比较 nginx 保留的字段），结束位置一致，HS 的两次提交各自恰好覆盖一次写出 | `TwoExec`、`TwoRepr`；三条 C 合同（`IRm`、`BRm`、`BRi`）；`Calls`、`ser_ok`、`Short` |
| `NgxTwoHS.ngx_two_requests_continuous` | 另外得到：两段输入在连接上首尾相接，第一段的剩余字节是第二段的初始输入，HS 连续 | 同上，另加 `NgxTwo.Continuous` |
| `NgxTwo.kept_answer` | 从正文入口到请求被接受，保持连接的回答只产生一次并保持不变 | 给定的运行 |
| `NgxTwo.request_here` | 从同一个正文入口存在一条不再读取的完成运行，其后就是下一请求的入口 | `kept_ok`、`kept_in`、`ExitAt`、`InitRep` |
| `TwoWit.two_exec`、`TwoWit.two_accepted` | 带正文 `abc` 的 `POST` 与其后的 `GET` 都被接受，连续执行版本的前提同时成立 | 被调函数是函数模型；C 一侧另由 `BodyWit.kept_run` 给出，不是贯穿两个请求的 C 执行 |

<!-- entry theorems-lines 3574 -->

## 具体实现验证 IV-VI-E（IV271–IV280）

见 [`iv-vi-e.md`](iv-vi-e.md)。定理在 `implementations/lifecycle/` 的 `NgxTwoHF.v` 与 `HFWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoHF.ngx_two_taken` | 给定的双请求执行对应一条 HF 服务器运行：字节逐状态到达，依次取走两个请求，剩余字节相同 | `TwoExec`、`TwoRepr`、`Continuous`；三条 C 合同；`Calls`、`ser_ok`、`Short`；`ReqPersists false q1`；`k_proxy d = false` |
| `NgxTwoHF.taken_requests` | HF 取走的请求、它们占用的字节，与 nginx 的接受位置和请求内容对应 | 上一条的结论，`TwoConform` |
| `NgxTwoHF.persists_goes_on` | 由 `ReqPersists` 得到 `MayGoOn` 的两个合取项 | `ser_ok` |
| `NgxTwoHF.persist_needed` | HF 服务器在一个请求之后还取走内容，则该请求允许连接保持 | 任意 `SRun` |
| `NgxTwoHF.ngx_two_taken_iff` | 其他前提固定时，存在对应的 HF 运行，当且仅当 `ReqPersists false q1` | 同 `ngx_two_taken`，去掉该条件 |
| `NgxTwoHF.taken_only` | HF 运行凡是取走的第 `i` 个请求，就是客户端的第 `i` 个，至多相差连续空格；不说明一定取走 | `ser_ok`；到达的字节不超出两个请求 |
| `HFWit.two_taken` | 带正文 `abc` 的 `POST` 与其后的 `GET` 满足全部前提 | 函数模型 |
| `HFWit.dev_exec`、`HFWit.dev_kept_open` | 两行 `Connection` 时 nginx 接受两个请求，HF 的服务器一旦取走第一个就不能继续 | 函数模型；C 记录为选取 |

<!-- entry theorems-lines 3575 -->

## 具体实现验证 IV-VI-F（IV281–IV290）

见 [`iv-vi-f.md`](iv-vi-f.md)。定理在 `implementations/lifecycle/` 的 `NgxTwoSafe.v` 与 `SafeWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoSafe.ngx_two_safe_drained` | 存在客户端写出两个请求的 `JRun`，它的观察等于 nginx 执行的观察，后者没有链式走私 | `NgxTwoHF.ngx_two_taken` 的前提；`c_persist c = true`；没有剩余输入 |
| `NgxTwoSafe.ngx_two_safe` | 同上，允许剩余输入 | `NgxTwoHF.ngx_two_taken` 的前提；一条覆盖全部到达字节的 HF 客户端运行 |
| `NgxTwoSafe.ngx_two_safe_direct` | nginx 执行的观察没有链式走私，不经过 HF | `NgxTwoHS.ngx_two_requests_continuous` 的前提；写方的前两段给定为 `ser q1`、`ser q2` |
| `NgxTwoSafe.accepted_written` | 与 nginx 两次接受对应的客户端请求均已完整写出 | `ngx_two_safe` 的结论 |
| `NgxTwoSafe.client_two_run` | HF 客户端写出两个请求的运行 | `ser_ok`、`ReqPersists false q1`、`c_persist c = true` |
| `NgxTwoSafe.joint` | 客户端与服务器各自的运行合成一条 `JRun` | 客户端尚未收到响应，写出覆盖到达 |
| `NgxTwoSafe.writers_same`、`NgxTwoSafe.readers_same` | HS 的写方与读方就是由文本和 nginx 接受位置得到的区间 | 前者只需客户端的文本；后者需要 IV-VI-D6 连续版本的前提 |
| `NgxTwoSafe.close_no_more` | 第二个请求说了 `close` 时，没有客户端运行能覆盖其后的字节 | `ser_ok` |
| `SafeWit.two_safe`、`SafeWit.ahead_safe` | 两层的前提都可以同时成立，后者有 5 个预读字节 | 函数模型 |
| `SafeWit.dev_safe` | IV-VI-E 的偏差执行没有 HF 对应，但观察没有走私 | 函数模型；C 记录为选取 |
| `SafeWit.obs_can_fail` | 这种形式的观察可以有链式走私 | 状态直接写出，不是运行到达的 |

<!-- entry theorems-lines 3576 -->

## 具体实现验证 IV-VII-A、IV-VII-B（IV291–IV310）

见 [`iv-vii-a.md`](iv-vii-a.md)。定理在 `implementations/lifecycle/`、`implementations/haproxy/bridge/` 与 `implementations/haproxy/h1/bridge/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapMany.hap_conn` | 任意多个请求：收到的字节、每个请求的内容、HS 的执行与 `ProcOrigin` | `IncOk`、`QuietOk`、`InitOk`、`HeadReads`；没有改写、没有 Transfer-Encoding、不是 CONNECT；最后一个请求已完成 |
| `ConnHS.hap_two_next` | 恰好两个请求的版本 | 同上 |
| `HapMany.conn_runs` | 每个请求是一次独立的运行，从前一个剩余的字节开始 | `InitOk` |
| `HapMany.conn_allowed`、`HapMode.goes_on`、`HapMode.stops` | 继续读取的必要条件；不满足时模型中没有 `Next` | `At`、`Next`；请求标志与响应部分以给定的 `History` 为条件；连接模式的函数模型 |
| `HapMode.stops_unsaid` | 模式可以变为关闭而响应没有说明 | 模式函数层的见证，不是连接执行 |
| `HeadMain.mach_reads`、`HeadInc.mach_inc_reads` | 标签机完成的头部调用与参考读法相同 | `mcfg_ok`、`CcRead`、`PostRead` |
| `HeadInc.mach_premises` | 标签机满足上层定理的四个阶段前提 | 同上 |
| `HeadCon.connect_differs` | 不排除 CONNECT 时该结论为假 | 函数模型 |
| `HapReuse.reuse_derived`、`HapNext.next_start` | 复用条件由代码路径推出；新请求恰好是初始状态加剩余字节 | `InitOk`、`At`、`Next` |
| `LifeHS.hap_whole`、`HapHF.hap_ahead` | 完成的请求已完整收到 | `HeadReads`、`QuietOk` |
| `ConnWit.HapC.posts_conn`、`ConnWit.HapC.two_posts`、`HeadTwo.two_on_machine` | 两个带正文的 POST，前提可以同时成立 | 函数模型 |

<!-- entry theorems-lines 3577 -->

## 具体实现验证 IV-VII-C（IV311–IV330）

见 [`iv-vii-c.md`](iv-vii-c.md)。定理在 `implementations/lifecycle/`、`implementations/conformance/`、`implementations/haproxy/bridge/` 与 `implementations/haproxy/h1/bridge/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapServer.hap_conform` | 任意多个请求：持久条件、内容、HF 的服务器运行、HS 的执行 | `HapServer.ConnM`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`、`HeadFlags`；没有改写、没有 Transfer-Encoding、不是 CONNECT；最后一个请求已完成 |
| `HapServer.kept_reqs_persist` | 后面还有请求的每个请求都满足 `ReqPersists`，对代理与非代理都成立 | 同上 |
| `HapServer.hap_server` | HF 的服务器运行；每个请求之后的位置与剩余字节相同 | 同上 |
| `HapServer.mode_histories`、`HapStream.tracked`、`HapStream.stream_history` | 每次复用都有连接模式的历史，其中恰好有一次请求自己的变化 | 流的标志等于各次写入的结果 |
| `HapHFConn.flags_persist`、`HapHFConn.kept_persists` | HAProxy 的保持条件等于 §9.3 的持久条件，HTTP/1.0 带 Transfer-Encoding 除外 | `HeadReads`、`HeadFlags` |
| `HapHFConn.kept_proxy`、`HapHFConn.old_client` | 对代理，恰好在 HTTP/1.1 及以上成立；HTTP/1.0 带 `keep-alive` 时请求侧判定的差异，不是一条复用的执行 | 后者是模型见证 |
| `HeadMain.mach_flags`、`HeadInc.mach_inc_flags`、`HeadWit.ref_flags` | 标签机的 `VER_11`、`CONN_CLO`、`CONN_KAL` 等于参考标志 | `mcfg_ok`、`CcRead`、`PostRead`；首次调用时两个标志为假 |
| `HapServerWit.three_requests` | 三个请求，含预读、等待期间到达的字节与最后的 `close` | 函数模型 |

<!-- entry theorems-lines 3578 -->

## 具体实现验证 IV-VII-D（IV331–IV350）

见 [`iv-vii-d.md`](iv-vii-d.md)。定理在 `implementations/lifecycle/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapSafe.hap_safe` | HAProxy 的观察等于一条 `JRun` 的观察，没有链式走私；完成的请求都已完整写出 | `HapServer.hap_conform` 的前提；`HapSafe.Wrote`、`ConnSafe.Client`；`us` 是该客户端已开始的文本（`ConnSafe.TextsOf`），合起来是已写出与待写出的字节；见到 FIN 时 `ConnSafe.Ended` |
| `HapSafe.hap_safe_texts` | 同上，客户端由定理给出 | 后续文本来自满足 `ser_ok` 的请求；有剩余输入时，除最后开始的请求外没有请求说 `close` |
| `HapSafe.hap_safe_direct` | 没有链式走私，不经过 HF | `HapSafe.Exe`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`；给定写方划分 |
| `HapSafe.reads_at` | 各读方恰好位于客户端各请求文本的位置 | 同上 |
| `HapSafe.log_conn`、`HapSafe.conn_log`、`HapSafe.log_connm`、`HapSafe.connm_log` | 执行记录与 `HapMany.Conn`、`HapServer.ConnM` 相同 | 无 |
| `HapSafe.no_client` | 最后一个请求说了 `close` 而仍有剩余输入时，没有客户端能覆盖 | `HapSafe.hap_safe` 对执行的前提 |
| `ConnSafe.joint`、`ConnSafe.client_covers`、`ConnSafe.close_no_more` | 与实现无关：两端运行的合成（允许 FIN），恰好写出给定字节的客户端，`close` 之后不再写 | 见报告 |
| `ConnSafe.obs_same`、`ConnSafe.places_safe`、`ConnSafe.persist_needed` | 与实现无关：观察的相等，给定位置的安全，持久条件的必要性 | 见报告 |
| `HapSafeWit.closed_safe`、`HapSafeWit.ahead_safe` | 含 FIN、含预读的见证 | 函数模型 |
| `HapSafeWit.mode_free` | 边界安全而不符合持久连接义务；`Conn` 不能推出 `ConnM` | 调用者语义中的执行 |
| `HapSafeWit.obs_can_fail` | 这种形式的观察可以有链式走私 | 状态直接写出，不是执行到达的 |

<!-- entry theorems-lines 3579 -->

## 具体实现验证 IV-VIII-A（IV363–IV382）

见 [`iv-viii-a.md`](iv-viii-a.md)。函数模型 `HapHtx.D`、`HapEmit.W` 在 `implementations/haproxy/bridge/`，定理在 `implementations/lifecycle/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapForward.forward` | 输出是一个满足 `ser_ok` 的请求，与客户端请求对应（`HapForward.FwdCorr`），严格语法恰好在输出末尾停下；没有满足 `ser_ok` 的请求能用 `ser` 写出它 | `ser_ok q`，不是 CONNECT，HAProxy 已读完，`HapForward.FlagsOf`，`HapHtx.D` 给出转发 |
| `HapForward.forward_octets` | 输出满足 `HFOctets.ReqOctets strict`，并且请求满足 `ser_ok`、与客户端请求对应 | 同上 |
| `HapForward.forward_held` | 同一结论，直接陈述在多路分解器的状态上：D 要么拒绝，要么转发 | `ser_ok q`，不是 CONNECT，运行已结束，`HapForward.FlagsOf`，目标以 `/` 或 `*` 开头，没有协议切换 |
| `HapForward.record_held` | 完成的状态给出 D 的输入，`body_len` 等于正文长度 | 运行已结束；长度部分另需没有分块编码 |
| `HapForward.client_record` | HAProxy 保存的字段列表恰好是 `index_all` 的结果，含次序 | `ser_ok q`，HAProxy 已读完 |
| `HapForward.decides` | 域内的请求不是被转发就是被拒绝 | 同 `HapForward.forward`，目标以 `/` 或 `*` 开头，没有协议切换 |
| `HapForward.fwd_connection`、`HapForward.fwd_upgrade`、`HapForward.fwd_kept` | 输出中 `Connection`、`Upgrade` 与保留字段的值和次序 | 函数模型；`HapForward.fwd_upgrade` 另需 `HapOutput.Good` |
| `HapOutput.w_bytes`、`HapOutput.w_request` | 完整输出的字节，以及它的读法 | `HapOutput.Good`、`HapOutput.Sound`（关于记录） |
| `HapOutput.written_prefix`、`HapOutput.written_whole`、`HapOutput.writes_all`、`HapOutput.no_error` | 部分输出是前缀，块用完时完整，可以写完，不会出错 | `HapEmit.W` 有定义 |
| `HapOutput.w_not_ser` | 输出不在 `ser` 的像里 | 同 `HapOutput.w_request` |
| `HapForwardWit.get_forward`、`HapForwardWit.post_forward`、`HapForwardWit.many_forward` | 无正文、定长正文、多字段的完整见证 | 函数阶段 |
| `HapForwardWit.length_lost`、`HapForwardWit.line_end_written` | 没有 `HapOutput.Good` 时，`HapEmit.W` 会丢掉正文，或把值中的换行原样写出 | 记录直接写出，不是执行到达的 |

<!-- entry theorems-lines 3579 -->

## 具体实现验证 IV-VIII-B1（IV383–IV394）

见 [`iv-viii-b1.md`](iv-viii-b1.md)。`u` 是 `HFOctets.ReqOctets strict` 意义下的请求文本。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapNgx.hap_ngx_two` | HAProxy 的输出 `o1`、`o2` 原样由 nginx 连续读取：边界、内容对应、没有链式走私 | `HapNgx.Through`；连接上的字节是 `o1 ++ o2 ++ …`；nginx 的双请求执行前提 |
| `HapNgx.through_octets`、`HapNgx.through_not_ser` | 输出是合法文本，并且不等于任何 `ser q` | `HapNgx.Through` |
| `LifeHS.ngx_first_text`、`LifeHS.ngx_client_text` | nginx 停在 `u` 的末尾，内容对应，后续字节原样剩余 | nginx 接受了请求 |
| `ConnHS.ngx_two_text`、`ConnHS.ngx_two_in_text` | 两个文本的两次运行，第二次可以从缓冲区中间开始 | 同上 |
| `NgxTwoHS.ngx_two_texts`、`NgxTwoHS.ngx_two_texts_continuous` | 双请求执行的对应；`NgxTwo.Continuous` 时两次读取是同一段字节 | `NgxTwo.TwoExec`、`NgxTwo.TwoRepr` |
| `NgxTwoSafe.text_safe_direct` | 没有链式走私，其他写入任意 | 同上，`NgxTwo.Continuous` |
| `HapNgxWit.hap_ngx_joined` | 全部前提同时成立的一次执行 | 函数模型；正文结束时的记录直接写出 |

<!-- entry theorems-lines 3579 -->

## 具体实现验证 IV-VIII-B2（IV395–IV412）

见 [`iv-viii-b2.md`](iv-viii-b2.md)。函数模型 `HapBack.bstep` 在 `implementations/haproxy/bridge/`，定理在 `implementations/lifecycle/`。所有结论都对从新连接开始的任意有限运行 `HapBack.brun` 成立。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapBackConn.hap_sent`、`HapBackConn.hap_put` | 发送的、进入缓冲区的字节是 `o1 ++ … ++ om ++ p`，`p` 是下一个文本的真前缀；每个文本合法并对应一个客户端请求 | `HapBackConn.Sourced` |
| `HapBackConn.hap_sent_two` | 至少两个请求完整被内核接受时，接受的字节是 `o1 ++ o2 ++ 后续` | 同上 |
| `HapBackConn.sent_arranged`、`HapBackConn.put_arranged` | 只有排列 | 每个消息有文本 |
| `HapBackConn.order` | 进入的字节 = 已发送 ++ 已丢弃 ++ 仍在缓冲区 | 同上 |
| `HapBackConn.put_whole` | 空闲时全部请求完整进入缓冲区；有流附着时它之前的请求完整进入缓冲区 | 同上 |
| `HapBackConn.fin_sent`、`HapBackConn.err_stops`、`HapBackConn.sent_grows` | 正常结束时全部发送；出错后不再发送；已发送的只增加 | `HapBackConn.fin_sent` 需要每个消息有文本 |
| `HapBackConn.received_arranged` | 服务器收到的字节有同样的排列 | 收到的是已发送字节的前缀（IV-O389） |
| `HapBackWit.two_and_part`、`HapBackWit.idle_unsent`、`HapBackWit.normal_end` | 两个完整请求加第三个的一部分；未被内核全部接受即可复用；正常结束而最后一个不完整 | 函数模型的运行 |
| `HapBackWit.unfinished_then_next` | 一个文本的真前缀后接另一个文本，不是排列 | 字节直接写出，不是运行到达的；不是某一项复用条件的必要性证明 |

<!-- entry theorems-lines 3580 -->

## 具体实现验证 IV-VIII-C（IV413–IV442）

见 [`iv-viii-c.md`](iv-viii-c.md)。执行域是 `HapToNgx.Hops`，来源绑定的前提是 `HapOrigin.xstep`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgx.content` | nginx 接受的请求与它追溯到的客户端请求有相同的方法、目标、版本、正文与双方保留的字段 | `HapToNgx.Hops` |
| `HapToNgx.boundaries` | 两个请求占 `[0, 长度(o1))` 与其后的 `长度(o2)` 个字节，`o1`、`o2` 是 HAProxy 的实际文本 | 同上 |
| `HapToNgx.origins`、`HapToNgx.origin_unique`、`HapToNgx.origin_once`、`HapToNgx.origin_order` | 每个接受的请求有唯一的客户端序号，不重复，次序保持 | 同上 |
| `HapToNgx.origins_first` | 来源恰好是第一个与第二个客户端请求 | 同上，且这两个请求都没有去往别处 |
| `HapToNgx.covers`、`HapToNgx.two_accepted_whole` | nginx 接受两个请求时，两个文本已完整到达 | 收到的字节是文本序列的前缀 |
| `HapToNgx.second_hop_safe`、`HapToNgx.both_hops_safe` | 第二跳、两跳各自没有链式走私 | `HapToNgx.Hops` |
| `HapOrigin.reads_records` | 一次执行中第 `n` 个完成的状态是客户端第 `n` 个请求的完整读取 | `HapSafe.Exe`，客户端写出的是 `ser q` |
| `HapOrigin.run_who`、`HapOrigin.run_sorted`、`HapOrigin.first_two`、`HapOrigin.sourced` | 附着的消息与请求序号的对应，序号严格递增，推出 `HapBackConn.Sourced` | `HapOrigin.xrun`；`HapOrigin.sourced` 另需标志字的含义 |
| `HapToNgxWit.bound`、`HapToNgxWit.post_then_get`、`HapToNgxWit.post_twice` | 来源绑定；POST 与 GET 的完整执行；两个相同的 POST 有不同的来源 | 函数模型的运行 |

<!-- entry theorems-lines 3590 -->

## 具体实现验证 IV-IX-A（IV443–IV456）

见 [`iv-ix-a.md`](iv-ix-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgxHF.second_client` | 有一个 HF 客户端恰好写出内核从 HAProxy 接受的字节，它的请求对应客户端的请求 | `HapToNgx.Hops`，已发送的字节非空 |
| `HapToNgxHF.second_hop_run` | HAProxy 到 nginx 的连接是一条 HF 连接运行，服务器取走 nginx 接受的两个请求，观察相同 | `HapToNgx.Hops`；客户端支持持久连接，服务器不是代理 |
| `HapToNgxHF.both_hops_run` | 两跳的 HF 连接运行并列，取走的请求内容与来源对应，次序保持 | 同上，加 `HapSafe.hap_safe` 的条件 |
| `HapKeep.left_clean` | HAProxy 重写后的 `Connection` 值没有 `close` 与 `keep-alive` 元素 | 值中没有 CR、LF |
| `HapKeep.closes_iff_own`、`HapKeep.persists_iff_own` | 写出的请求不持久，当且仅当 HAProxy 自己加了 `close` | `HapOutput.Good` |
| `HapKeep.reused_open`、`HapKeep.reused_persists` | 后端连接上除最后一个外的每个消息都没有要求关闭，读出的请求都持久 | `HapBack.brun`；持久另需 `HapBackConn.Sourced` |
| `NgxTextHF.ngx_texts_taken`、`NgxTextHF.texts_taken_iff` | nginx 对两个合法文本的执行对应 HF 服务器的运行；存在当且仅当第一个请求持久 | 与 `NgxTwoHS.ngx_two_texts_continuous` 相同 |
| `NgxTextHF.text_taken_ser` | 文本是 `ser q` 时就是 `NgxTwoHF.TwoTaken` | 无 |
| `NgxTextHF.texts_cover` | 任何合法文本序列的开头都由某个 HF 客户端恰好写出 | 除最后一个外的请求不说 `close` |
| `NgxTextHF.ngx_texts_safe` | 两端是一条连接运行，没有链式走私，两个请求已完整写出 | 第一个请求持久，客户端覆盖到达的字节 |
| `HapToNgxHFWit.both_twice`、`HapToNgxHFWit.both_get` | 全部条件同时成立的两个见证 | 函数模型的运行 |

<!-- entry theorems-lines 3600 -->

## 具体实现验证 IV-IX-B（IV457–IV486）

见 [`iv-ix-b.md`](iv-ix-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapOptions.source_sent` | 后端连接上附着的每个消息都满足 `HapOptions.Sent` | `HapBackConn.Source` |
| `HapOptions.rw_elems`、`HapOptions.options_out` | 列表改写恰好保留通过检查的元素；输出的连接选项是客户端的选项去掉三个，可能加上 `close` | 值中没有 CR、LF；`HapOptions.Sent` |
| `HapLength.parse_dec`、`HapLength.length_text` | HAProxy 接受的 `Content-Length` 恰好是十进制文本 | 拒绝前导零的固定配置 |
| `HapRules.rules_kept`、`HapRules.rule_length` | 编码、scheme、方法、目标、版本、`Host`、`Authorization`、正文、trailer 与长度义务对任何配置成立 | `HapOptions.Sent` |
| `HapRules.rule_max`、`HapRules.rule_fields`、`HapRules.rule_proxy_auth` | 三项义务成立的充要条件 | 同上 |
| `HapRules.rule_host_named`、`HapRules.rule_named`、`HapRules.rule_known` | `Host` 与 `Connection` 点名的字段带原值转发；`Keep-Alive`、`Proxy-Connection` 未点名时违反 SHOULD | 同上 |
| `HapRules.named_twice`、`HapRules.rule_keep_alive` | 点名的字段值不同的两个请求，没有配置能使两者都满足；`keep-alive` 点名 `Keep-Alive` 时单个请求就不满足 | 同上 |
| `HapRules.rule_via`、`HapRules.never_forwarded` | 请求的 `Via` 中没有代理的名字时，输出不满足 `FwdReq` | 同上 |
| `HapRules.forward_iff`、`HapRules.only_via` | `FwdReq` 剩余条件的充要形式（七项）；在输出记录中补上 `Via` 成员后满足全部义务 | 同上；后者另需 `HapRules.Simple` |
| `HapToNgxRules.hop_sent`、`HapToNgxRules.hop_rules` | 结论适用于第二跳取走的两个请求 | `HapToNgx.Hops` |
| `HapToNgxRules.hops_with_via`、`HapRulesWit.all_go` | 两跳上的正向见证；全部例子满足前提 | 函数模型的运行 |
| `HapRulesWit.trace_zero`、`HapRulesWit.keep_alive_left`、`HapRulesWit.hop_differs`、`HapRulesWit.host_named`、`HapRulesWit.te_unnamed`、`HapRulesWit.loop_goes` | 各项差异的反例 | 函数模型的运行 |

<!-- entry theorems-lines 3610 -->

## 具体实现验证 IV-IX-FINAL（IV487–IV500）

见 [`iv-ix-final.md`](iv-ix-final.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgxFinal.request_direction` | 对同一组请求与同一条 HF 运行，内容、边界、来源、次序、持久条件、第二跳的边界安全同时成立，转发义务的分类适用 | `HapToNgx.Hops`，以及 HAProxy 读取合同、容量上界、nginx 初始化、缓冲区与 `Calls` 合同，客户端支持持久连接，服务器不是代理；完整列表见报告 |
| `HapToNgxFinal.safe_not_forwarding` | 一条第二跳运行边界安全，取走的两个请求都不满足完整的 `FwdReq` | 函数模型的运行；代理配置取 `HapRulesWit.px0` |

<!-- entry theorems-lines 3611 -->

## 具体实现验证 IV-X-A（IV501–IV530）

见 [`iv-x-a.md`](iv-x-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFwdRec.fwds_step`、`HapFwdRec.fwds_source`、`HapFwdRec.fates` | 转发记录只由附着产生；每一项来自该序号的客户端请求；每个读完的请求恰好处于四种状态之一 | `HapOrigin.xrun`；来源另需读取合同与标志字的含义 |
| `HapFwdRec.fwds_once`、`HapFwdRec.fwds_order` | 不重复，次序相同 | `HapOrigin.xrun` |
| `HapFwdObs.up_text`、`HapFwdObs.up_seq`、`HapFwdObs.kernel_phase` | 上游写方记录的值就是其区间中文本的内容；区间有序不相交；只有最后一个已开始的消息可以是部分的 | `HapFwdRec.Bound` 与读取合同 |
| `HapFwdC.req_fwdc`、`HapFwdC.fwdc_iff` | `FwdC` 的前三项在 `FwdCorr` 下成立，`FwdC` 等价于第四项；任意有限个请求，任意截取处 | 同上 |
| `HapFwdC.cut_together` | 前三项成立当且仅当两份记录在同一处截取 | 同上 |
| `HapFwdC.relation_iff`、`HapFwdC.equal_not`、`HapFwdC.rules_never` | 前三项对关系 `T` 成立当且仅当 `T` 对每一对成立；相等与 `FwdReq` 一般不成立 | 同上；`kept` 选出的字段名不是小写；`Via` 中没有该代理 |
| `HapFwdC.known_rest`、`HapFwdC.hcc2_rest` | `Known2` 与 `HCC2` 的剩余条件 | 同上，一条客户端连接，客户端的写方记录恰好是读完的请求 |
| `HapFwdRules.loose_bound`、`HapFwdRules.strange_uncovered`、`HapFwdRules.mixed_wrong`、`HapFwdRules.again_twice` | 没有“只附着一次”时前三项仍成立；另两条规则去掉后各有一个反例 | 函数模型的运行 |
| `HapFwdHops.hops_fwdc` | 请求方向总定理中的两个请求就是转发记录的前两项 | `HapToNgx.Hops` 等，同 `HapToNgxFinal.request_direction` |
| `HapFwdHops.twins_seen`、`HapFwdHops.three_cuts`、`HapFwdHops.equal_case` | 相同请求、未完成的写出与相等成立的见证 | 函数模型的运行 |

<!-- entry theorems-lines 3612 -->

## 具体实现验证 IV-X-B（IV531–IV560）

见 [`iv-x-b.md`](iv-x-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ReqProj.hcci_req`、`ReqProj.hcci_split`、`ReqProj.hcc2_split`、`ReqProj.req2_local` | `HCCI`、`HCC2` 的请求投影；原定义等于投影加响应条件；两跳的投影等于每跳的投影加 `ReqFwdC` | 蕴含无条件；等价需要写方已知，拆分另需 `ObsWF`、`Known` 或 `Known2` |
| `HapReads.places_reads`、`HapReads.hap_reads`、`HapReads.unread` | HAProxy 的读取记录；第 `n` 个读取在客户端第 `n` 个请求处，内容满足 `HapReads.Held`；剩余字节是后续文本的前缀 | `HapSafe` 的执行域与读取合同 |
| `NgxReads.takes_one`、`NgxReads.ngx_texts`、`NgxReads.holds_values`、`NgxReads.behind` | nginx 持有的请求唯一；两个区间与内容对应 HAProxy 的前两个消息；后续消息的到达状态 | `HapToNgx.Hops` 等 |
| `HapReqC.first_hop`、`HapReqC.second_hop` | 每一跳的请求一致，当且仅当未完成的读取位于下一个消息处 | 第一跳不需要服务器；第二跳需要 `HapToNgx.Hops` 等与 `2 <= j` |
| `HapReqC.request_history` | 两跳请求一致与请求转发一致在同一次执行上成立，条件同上 | `HapToNgx.Hops` 等，`HapReqC.Sees` |
| `HapReqC.chain`、`HapReqC.origin_chain` | nginx 的每个读取有唯一的客户端来源，内容逐段对应 | 同上 |
| `HapReqC.whole_rest` | `HCC2` 恰好还要求响应条款 | 同上，加 `Known2` 与两个位置条件 |
| `HapReqHop3.lift_values`、`HapReqHop3.lift_iff`、`HapReqHop3.cuts` | `RHop3.Cons3` 的转发值条款成立，其余条款是每跳的 `HCCIx` 与响应；转发记录落后于写方时不良构，超前时不被发现 | `fo` 为空依赖 IV-O390 |
| `HapFwdKeeps.decisions_kept`、`HapFwdKeeps.end_to_end` | 定界、目标、列出的转发决定与 100 (Continue) 的期待在转发前后相同 | `ser_ok` 与 `FwdCorr`；到 nginx 另需 `NgxHF.Corresponds` |
| `HapFwdKeeps.persistence_open`、`HapFwdKeeps.persistence_free`、`HapFwdKeeps.upgrade_free`、`HapFwdKeeps.te_free`、`HapFwdKeeps.underscore_free` | 同一输入的两个合法输出可以有不同的持久性；关系不约束后三类字段 | `FwdCorr`；第一条是具体见证 |
| `HapFwdKeeps.sent_more`、`HapFwdKeeps.more_persistence` | HAProxy 的消息满足更强的关系 `HapFwdKeeps.FwdMore`；保持连接只取决于 HAProxy 是否加 `close` | `HapOptions.Sent` |
| `HapReqWit.suffix_history` | 主定理的见证与 `ip` 位置错误的反例 | 函数模型的运行 |

<!-- entry theorems-lines 3613 -->

## 具体实现验证 IV-X-C1（IV561–IV590）

见 [`iv-x-c1.md`](iv-x-c1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapRelay.read_stream`、`HapRelay.relay_ends`、`HapRelay.relay_forwarded` | 每个读出的响应有唯一的流；回传的两端存在且值相同；回传沿请求转发关系 | `HapRelay.yrun`，三条规则可以全部关闭 |
| `HapRelay.reads_in_order`、`HapRelay.writes_in_order`、`HapRelay.relay_numbers`、`HapRelay.relay_up`、`HapRelay.relay_once` | 响应的序号等于请求的序号；次序保持，不重复 | 规则 `r_done`、`r_next` |
| `HapRespSrc.reads1_app`、`HapRespSrc.read_places`、`HapRespSrc.relay_source` | 后续字节不影响响应的读取；HAProxy 的切分与服务器的文本相同；回传的响应是为该消息生成的 | 规则同上；服务器接口 `HapRespSrc.Served`（IV-O397a） |
| `HapRespSrc.rest_closes` | 有未读字节时后端连接不再复用 | 规则 `r_rest` |
| `HapRespObs.relays_ok`、`HapRespObs.relays` | R-IV 中关于 `fr` 的条款 | 三条规则；`HapRespObs.relays` 另需 `HapRespObs.history` 的条件 |
| `HapRespObs.cut_refs`、`HapRespObs.cut_covers`、`HapRespObs.cut_same` | 转发记录与写方截取的条件 | `HapFwdRec.Bound` |
| `HapRespObs.answers`、`HapRespObs.known`、`HapRespObs.history` | `Answers`、`Known2` 成立；完整 `HCC2` 当且仅当两个未完成的读取位置正确 | `HapToNgx.Hops`、`HapReqC.Sees`、`HapRespSrc.Served`、`HapRespObs.SeesResp` |
| `HapRespHop4.wf4`、`HapRespHop4.cons4`、`HapRespHop4.safe4` | 同一观察满足 `RHop4.WF4`；满足 `Cons4` 当且仅当两个未完成的读取位置正确；请求的值完整时为 `Safe4` | 同上；`full` 是参数 |
| `HapRelayRules.equal_answers`、`HapRespWit.answered_twice` | 相同请求与相同响应的见证，全部前提同时成立 | 函数模型的运行 |
| `HapRelayRules.undone`、`HapRelayRules.skipped`、`HapRelayRules.left_over`、`HapRelayRules.late_excess`、`HapRespWit.undone_seen` | 关闭规则或违反服务器接口时错误归属的执行 | 函数模型的运行，不是真实程序的行为 |

<!-- entry theorems-lines 3614 -->

## 具体实现验证 IV-X-C2（IV591–IV610、IV621–IV629）

见 [`iv-x-c2.md`](iv-x-c2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxRespGen.gen_source`、`NgxRespGen.gen_order`、`NgxRespGen.gen_step`、`NgxRespGen.gen_bound` | nginx 的每个响应有唯一的请求对象；次序相同；每个响应在请求接受之后才开始；数目不超过已接受的请求 | `NgxRespGen.nrun`，四条规则打开 |
| `NgxRespGen.gen_octets`、`NgxRespGen.gen_bound_early` | 内核取走的字节是响应文本的前缀；允许提前回答时至多多出一个响应 | 同上；第二条不需要 `g_wait` |
| `NgxRespText.ngx_reads`、`NgxRespText.ngx_client` | HAProxy 与 RFC 客户端把 nginx 的响应文本读成同一个状态码与正文 | `NgxRespText.nresp_ok`，方法不是 CONNECT |
| `NgxServed.log_method`、`NgxServed.served_made`、`NgxServed.relayed_made` | HAProxy 与 nginx 记得的方法相同；`HapRespSrc.Served` 成立；回传的响应是 nginx 持有该请求时生成的 | `HapToNgx.Hops`、`NgxReads.Holds`、`NgxRespGen.nrun`、`NgxServed.Wire` |
| `NgxServed.history_ngx`、`NgxServed.wf4_ngx`、`NgxServed.cons4_ngx` | IV-X-C1 的 `HCC2`、`WF4`、`Cons4`，不含服务器接口 | 同上，加 `HapReqC.Sees`、`NgxServed.SeesNgx` |
| `HapRespOut.put_kept`、`HapRespOut.put_values`、`HapRespOut.put_length` | HAProxy 写出的响应保持除三个字段外的全部字段，保持内容长度 | 函数模型，没有执行域限制 |
| `HapRespOut.put_fields_ok`、`HapRespOut.put_client`、`HapRespOut.put_status` | 字段的变化只有小写名与至多一个 `connection: close`；RFC 客户端读回状态码、正文与这些字段 | `HapRespOut.Out_ok`、`HapRespOut.Fits_m` |
| `HapRespOut.z_run`、`HapRespOut.z_len`、`HapRespOut.z_at` | 带字节的执行是原来执行的受限精化；区间是这些字节的位置；回传的响应所在区间是它的文本 | `HapRespOut.zrun` |
| `NgxToClient.relayed_octets`、`NgxToClient.relayed_read`、`NgxToClient.relayed_fields` | 客户端以请求 `j` 的方法读回 nginx 为该请求生成的状态码、正文与字段，并停在下一个响应开始处 | `NgxServed.served_made` 的条件，`HapRespOut.zrun`，响应已到达 |
| `NgxToClient.client_places`、`NgxToClient.took_ok` | 按次序读取的 RFC 客户端找到 HAProxy 写出响应的位置 | 同上，前 `c` 个响应都是回传的 |
| `NgxRespGenWit.two_made`、`NgxToClientWit.both_ways`、`NgxToClientWit.sizes`、`NgxToClientWit.other_content` | 全部前提同时成立的见证；内容不同时观察相同 | 函数模型的运行 |
| `NgxRespGenWit.made_twice`、`NgxRespGenWit.none_made`、`NgxRespGenWit.lost`、`NgxRespGenWit.early` | 每条规则关闭后的执行 | 函数模型的运行，不是真实程序的行为 |

<!-- entry theorems-lines 3615 -->
## 具体实现验证 IV-X-C2 之二：HCC v1（IV611–IV620、IV629–IV630）

见 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccView.held_view`、`HccView.ngx_view`、`HccView.fwd_view`、`HccView.cons_views` | 四份请求视图满足 HCC v1 的 `qok`、`qok` 与 `qfwd` | `HapToNgx.Hops`、`HccView.Dom` |
| `HccView.star_out` | `*` 不在 `HccView.Dom` 中 | 无 |
| `HccLife.wf_up`、`HccLife.wf_cl`、`HccLife.stat_wf`、`HccLife.agree_up`、`HccLife.agree_client`、`HccLife.relay_views` | 四份响应视图的良构、同连接一致与跨连接保持 | `NgxServed.served_made` 的条件，`HapRespOut.zrun`，响应已到达 |
| `HccLife.hcc_wf`、`HccLife.hcc_needs` | 观察良构；宣布关闭的响应是最后一个，这是良构的必要条件 | 第一条以 IV-O404 为前提 |
| `HccLife.hcc_consistent`、`HccLife.hcc_complete` | `HCCv1.Consistent` 与 `HCCv1.Complete` 的充要条件 | 同上 |
| `HccLife.hcc_safe`、`HccLife.hcc_gap`、`HccLife.hcc_viol`、`HccLife.hcc_observed` | HCC v1 的判定 | 同上，P1 至 P9 |
| `HccLife.client_goes`、`HccLife.client_stops` | 收到关闭宣布后停止的客户端读到哪些响应 | 前 `c` 个响应都是回传的；第二条以 IV-O404 为前提 |
| `HccConn.end_wf`、`HccConn.end_needs`、`HccConn.end_free` | 连接结束标志的良构；最后的宣布未知时取值不影响良构 | 无 |
| `HccLifeWit.judged_safe`、`HccLifeWit.judged_gap` | `Safe` 与 `Gap` 的见证 | 函数模型的运行 |

<!-- entry theorems-lines 3616 -->

## 具体实现验证 IV-X-C3：连接关闭与复用（IV631–IV660）

见 [`iv-x-c3.md`](iv-x-c3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxClose.crun_n`、`HapClose.hrun_z` | 带控制状态的执行仍是原来的执行 | 无 |
| `NgxClose.ann_says`、`HapClose.mode_says` | 响应头宣布的内容等于当时的控制状态 | IV-O406、IV-O407 的 `c_head` |
| `NgxClose.ngx_last`、`HapClose.hap_last` | 控制状态禁止复用时生成的响应是连接上的最后一个 | IV-O406、IV-O407 的 `c_down` 与 `c_use` |
| `HccClose.last_up`、`HccClose.last_client` | 两条连接上，视图宣布关闭的响应是最后一个 | `HapToNgx.Hops`，带控制状态的两个执行 |
| `HccClose.client_reads` | 遇到关闭就停止的客户端读到前 `c` 个响应 | 前 `c` 个响应都是回传的 |
| `HccClose.end_ctl`、`HccClose.closed_other` | 控制记录给出的结束标志满足 `EndWF`；连接实际结束不能充当它 | 无 |
| `HccClose.may_end` | HAProxy 在任何时候都可以结束连接，记录不变 | 无 |
| `HccClose.ctl_wf`、`HccClose.closed_consistent`、`HccClose.closed_complete`、`HccClose.closed_safe`、`HccClose.closed_gap`、`HccClose.closed_viol`、`HccClose.closed_observed` | HCC v1 的良构、一致、完整与判定，不以 IV-O404 为前提 | P1 至 P7、P9 至 P11 |
| `HccCloseWit.closes`、`HccCloseWit.first_keeps`、`HccCloseWit.hops_differ`、`HccCloseWit.one_arrived`、`HccCloseWit.one_unread` | 关闭决定、到达与未读请求不同的执行，判定都是 `Safe` | 函数模型的运行 |
| `HccCloseWit.head_or_not` | 同一响应头按 HEAD 与按 POST 读取的边界不同 | 字节层，没有双向执行 |
| `HccCloseWit.ngx_no_head`、`HccCloseWit.ngx_no_down`、`HccCloseWit.ngx_no_use`、`HccCloseWit.hap_no_head`、`HccCloseWit.hap_no_down`、`HccCloseWit.hap_no_use` | 去掉任一规则，宣布关闭的响应后面可以还有响应 | 函数模型的运行 |

<!-- entry theorems-lines 3617 -->

## 具体实现验证 IV-X-D1：请求与响应执行的实现对应（IV661–IV690）

见 [`iv-x-d1.md`](iv-x-d1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxJoint.control` | 共同执行的响应部分是 `NgxClose.crun` 的执行，第 `i` 个对象回答第 `i` 个生命周期保存的值 | IV-O410 |
| `NgxJoint.requests`、`NgxJoint.two_exec` | 每个生命周期是一次被接受的请求执行；两个生命周期给出 `NgxTwo` 的全部条件 | IV-O410 |
| `NgxJoint.any_place` | 对象的地址任意改变，包括全部相同，执行与生命周期不变 | 无 |
| `NgxJoint.all_lives_of`、`NgxJoint.all_lives` | `NgxTwo` 的执行是一次共同执行，两个生命周期的终点是原来的两个接受状态 | 两个请求值、两个合法响应、保持决定相符、第二个请求经过处理器入口 |
| `HapPtr.simulated_log`、`HapPtr.simulated` | 指针执行都能补上编号，成为 `HapClose.hrun` 的执行 | IV-O408、IV-O409 |
| `HapPtr.ptr_bound`、`HapPtr.ptr_relayed` | 后端消息依次是客户端请求的转发决定；回传沿转发记录 | 同上，IV-O394、IV-O395 |
| `HapPtr.apart` | 等待附着的流不是后端连接指向的流 | 释放规则 `f_free` |
| `HapPtr.stale` | 没有释放规则时，地址重用使后端连接指向第二个请求的流 | 函数模型的运行 |
| `HccJoint.joined` | 由 `HccJoint.Joint` 得到 IV-X-C3 主定理的全部实现条件 | `HccJoint.Joint` |
| `HccJoint.joint_observed`、`HccJoint.joint_safe_bound`、`HccJoint.joint_safe` | HCC v1 的良构、一致与判定，不以 IV-O390、IV-O393、IV-O401b 为前提；这次执行的观察存在 | P1、P3、P4、P6、P7、P9 至 P11，IV-O394、IV-O395、IV-O401a、IV-O401c、IV-O408 至 IV-O410 |
| `HccJointWit.ngx_head`、`HccJointWit.hap_head`、`HccJointWit.head_place`、`HccJointWit.head_joint`、`HccJointWit.head_both` | HEAD 与 POST 的双向执行，两个流先后在同一地址，判定是 `Safe` | 函数模型的运行 |
| `HccJointWit.head_forgotten` | 把 HEAD 的响应当作 POST 的响应读取，会多取两个字节 | 字节层 |

<!-- entry theorems-lines 3618 -->

## 具体实现验证 IV-X-D2：未完成读取的实现语义（IV691–IV720）

见 [`iv-x-d2.md`](iv-x-d2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapPartial.partial`、`HapPartial.seen_none` | HAProxy 已检查与已交出的字节在当前请求之内；没有头部调用时为零 | IV-O411；不是 CONNECT，没有 Transfer-Encoding，没有拒绝 |
| `HapPartial.ahead_fits`、`HapPartial.ahead_received` | 未完成读取的区间非空，从最后一个完成的请求的末尾开始，在客户端的下一条消息与已收到的字节之内 | 同上 |
| `NgxPartial.partial_in` | nginx 的 `b->pos` 在当前请求之内，头部区中严格在末尾之前 | 没有拒绝或截断，正文按长度读取 |
| `NgxPartial.carried` | 保持连接时留给下一个对象的，是前一个请求之后已读入的字节 | 继承的交接合同 |
| `NgxPartial.ngx_ip_in` | 第三个请求的未完成读取在写方的第三条消息之内 | 两个已接受的请求；同上 |
| `HccPartial.client_reading`、`HccPartial.server_reading`、`HccPartial.server_place` | 两侧的 `IpOK` 与 `Fits`；nginx 正在读取的消息已有字节发出 | `HccJoint.Joint` 与 `HccPartial.Reading` |
| `HccPartial.silent_client`、`HccPartial.silent_server` | 区间是 `None` 的准确条件 | 无 |
| `HccPartial.partial_verdict`、`HccPartial.partial_exists` | HCC v1 的良构、一致与判定，两个 `ip` 由状态给出；这样的观察存在 | P1、P3、P4、P6、P7、P10、P11，IV-O394 至 IV-O396、IV-O401a、IV-O401c、IV-O405、IV-O408 至 IV-O411 |
| `HccPartial.numbers_free` | 不同的合法编号给出相同的 `ip` 与相同的判定 | 同上 |
| `MachStop.mach_stops`、`HeadInc.mach_inc_stops` | 仍在等待的头部调用没有越过第一个空行 | 标签机；没有改写过的执行 |
| `HccPartialWit.partial_run` | 两侧各停在请求中途的二十种状态，条件同时成立，判定是 `Safe` | 函数模型的运行 |

<!-- entry theorems-lines 3619 -->

## 具体实现验证 IV-X-D3-A：信息性响应（IV721–IV740）

见 [`iv-x-d3a.md`](iv-x-d3a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxInterim.once`、`NgxInterim.counted`、`NgxInterim.answered` | nginx 为每个请求至多写一个 100，在它的最终响应之前；最终响应由该请求的对象生成 | IV-O410、IV-O413 |
| `HapInterim.stays`、`HapInterim.taken` | 100 不推进事务；已发生的事件中每个请求至多一个最终响应，是它的最后一个事件 | IV-O408、IV-O409、IV-O412 |
| `HapInterim.owner`、`HapInterim.ordered`、`HapInterim.none_lost` | 回传的事件属于转发出去的那条消息；次序保持，没有跳过 | 同上 |
| `HccInterim.matched`、`HccInterim.relayed_for` | HAProxy 读到的事件就是 nginx 的前若干个事件；回传归属于原请求 | `HccInterim.IJoint` |
| `HccInterim.projected`、`HccInterim.plain_joint` | 去掉 100 是 IV-X-D2 的执行，反之亦然 | 同上 |
| `HccInterim.client_events` | 客户端读到的位置就是响应事件的位置 | 这些事件都是回传的，并且已经到达 |
| `HccInterim.interim_observed` | 含 100 的观察良构、一致；后续请求的目标都能识别时是 `Safe` | `HccInterim.IJoint`、`HccPartial.Reading`，写出的事件都是回传的 |
| `HccMerge.merged` | 一般的 HCC v1 观察：加入回传的信息性响应之后仍然良构、一致、完整 | 无程序内容 |
| `HccExpand.mixed_hcc` | 一个请求既有回传的响应又有无来源的响应时，观察不是 `Safe` | 观察良构 |
| `HccInterimWit.twice_safe`、`HccInterimWit.told_apart` | 两个相同的请求、四个响应事件，客户端的五个位置都是 `Safe` | 函数模型的运行 |

<!-- entry theorems-lines 3620 -->

## 具体实现验证 IV-X-D3-B1：定长请求的流式转发（IV741–IV770）

见 [`iv-x-d3b1.md`](iv-x-d3b1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFeed.projection`、`HapFeed.embedding` | 当前请求到齐时，流式执行的终态与某个 `HapInterim` 执行的终态在程序状态与事件清单上一致；`HapInterim` 的每个执行有状态与事件相同的流式执行。不保持中间时序 | IV-O414；后者要求客户端侧符合 `HapSafe.Exe` |
| `HapFeedOut.now_put`、`HapFeedOut.body_prefix`、`HapFeedOut.not_done` | 正文到达途中，写出的是先前消息的完整文本加上“头部与已取得正文”的前缀；写出方不会结束这条消息 | 定长正文，仍有剩余；头部良好（`HapFeedOut.Goods`） |
| `HapFeedOut.end_put`、`HapFeedOut.body_all` | 正文到齐并写完时，写出的正文等于收到的正文 | 同上，正文已到齐 |
| `HapFeedOut.put_grows`、`HapFeedOut.sent_order` | 已写出的内容不变；内核接受的是写入内容的前缀 | 无 |
| `HapFeedSrc.feed_source` | 写出的字节是对应于当前客户端请求的一条合法请求的真前缀 | IV-O380，也用于正在到达的请求 |
| `HccFeed.causal`、`HccFeed.feed_ngx`、`HccFeed.feed_partial` | 每个接收方只有发送方已给出的字节；nginx 已读的内容在这些字节之内 | 同上；`feed_partial` 限于第三个请求 |
| `HccFeed.to_interim`、`HccFeed.feed_observed` | 两个请求到齐后满足 `HccInterim.IJoint`；观察良构、一致，目标都能识别时是 `Safe` | `HccFeed.Done`、`HccPartial.Reading` |
| `HccFeedWit.waits_run`、`HccFeedWit.waits_safe` | HAProxy 写出 100 时正文尚未发送，随后正文发送、转发并得到回答；同一终态的四种观察都是 `Safe` | 函数模型的运行 |
| `HccFeedWit.body_waits` | 对这个客户端的每个执行：HAProxy 有第二个请求的正文字节时，它的输出已经含有 100 | 客户端策略 `Waits` |

<!-- entry theorems-lines 3621 -->

## 具体实现验证 IV-X-D3-B1-R：正文晚到后的 nginx 连接复用（IV771–IV800）

见 [`iv-x-d3b1r.md`](iv-x-d3b1r.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxLate.reader_exact`、`NgxLate.reader_same` | 缓冲区中的字节加上读到的字节，等于取走的正文加上剩下的字节；剩下的与分段方式无关 | IV-O418 |
| `NgxLate.reader_tight` | 正文有一部分是后来读到的时，结束时两个缓冲区都是空的 | IV-O418，读取长度有 C 代码中的上界 |
| `NgxLate.no_lag` | 正文晚到的执行的终态，也由先读到相同字节的执行到达 | `SpecBodyEnd.copied_ok`（C 合同） |
| `NgxLateRun.brought`、`NgxLateRun.old_runs` | 每个新执行旁边有一个 `NgxInterim` 的执行，响应、编号、字节与当前对象相同；先前的执行都在内。不保持时间次序 | 对 `Expect` 的检查只看请求字段 |
| `NgxLateNext.exchange`、`NgxLateNext.exchange_text` | `R_0 ++ D = M ++ R_1`，`D` 是从请求开始到请求结束读到的全部字节，`M` 是请求的完整文本，下一个请求从 `R_1` 开始 | 后者要求连接上是合法请求 |
| `NgxLateNext.same_next` | 交接时已经取得的完整字节序列相同，下一个请求就得到相同的字节 | 同上 |
| `HccLate.late_order`、`HccLate.old_grun` | 三方时序中，每个接收方只有发送方已给出的字节；先前的执行都在内 | 无 |
| `HccLate.late_ngx`、`HccLate.late_partial` | nginx 已读的内容与未完成读取的区间 | 同 `HccFeed.feed_ngx`、`HccFeed.feed_partial` |
| `HccLate.late_interim`、`HccLate.late_observed` | 两个请求到齐后满足 `HccInterim.IJoint`；观察良构、一致，目标都能识别时是 `Safe` | `HccFeed.Done`、`HccPartial.Reading` |
| `HccLateWit.both_wait`、`HccLateWit.both_safe` | 两个请求在同一条后端连接上各自等到 100 才发送正文；同一终态的五种观察都是 `Safe` | 函数模型的运行 |
| `HccLateWit.both_order` | 对这个客户端的每个执行：HAProxy 有某个正文的字节时，它的输出已经含有对应的 100 | 客户端策略 `Waits2` |
| `HccLateWit.read_ahead` | 一次读取同时带来正文与下一个请求的 20 个字节，下一个请求从这些字节开始 | 没有读取上界的模型；定长正文在 C 代码中不出现 |

<!-- entry theorems-lines 3622 -->

## 具体实现验证 IV-X-D3-B2-A：提前最终响应（IV801–IV830）

见 [`iv-x-d3b2a.md`](iv-x-d3b2a.md)。结果 C，两个子域达到 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxEarly.attributed`、`NgxEarly.attributed_after` | 每个最终响应属于一个已完成的请求，或者是最后一个事件，属于处理器手中的当前请求 | 对 `Expect` 的检查只看请求字段 |
| `NgxEarly.early_counted` | 每个请求至多一个最终响应 | 同上 |
| `NgxEarly.settled`、`NgxEarly.late_runs` | 没有提前响应的状态由 `NgxLateRun` 的执行到达；先前的执行都在内。不保持时间次序 | 同上 |
| `NgxFate.fate_past` | 已完成请求的正文，每个字节都为它取走，全部是处理或全部是丢弃 | IV-O419、IV-O420b |
| `NgxFate.fate_open`、`NgxFate.shut_stays` | 未完成请求中，读取位置之后的字节既没有处理也没有丢弃；连接关闭后保持不变 | 同上 |
| `NgxFate.reuse_done`、`NgxFate.no_reuse_early` | 连接交给下一个请求时，正文已经全部取走，响应已经写完；提前响应的状态不能直接复用 | 同上 |
| `NgxEarlyNext.early_exchange`、`NgxEarlyNext.second_ip` | 下一个请求从上一个请求的结尾开始；第二个请求已读的区间 | 后者要求连接上是合法请求 |
| `HccEarly.early_order` | 三方时序中，每个接收方只有发送方已给出的字节 | 函数模型 `HccEarly.egrun` |
| `HccEarly.early_observed` | 第二个请求的正文未读完、响应可以已写出时，观察良构、一致，目标都能识别时是 `Safe` | `HccEarly.Whole`：HAProxy 已读完两个请求；并且已写完它们 |
| `HccLess.less_Safe`、`HccLess.less_Gap` | 只减少读方的信息，`Safe` 保持；去掉写方的列表，成为 `Gap` | 原观察良构、一致 |
| `HccLess.unfinished_viol`、`HccLess.safe_needs_message` | 只列已写完的消息时判为 `Viol`；`Safe` 的记录必须列出响应所属的完整消息 | 只涉及 HCC v1 的定义；要求没有连接级响应 |
| `HccEarlyWit.early_runs` | 提前响应、随后丢弃正文、关闭、复用四种执行 | 函数模型的运行 |
| `HccEarlyWit.no_duty` | 没有 IV-O419 时，交接给下一请求的缓冲区仍包含上一请求的未处理正文 | 去掉前提的模型，不是关于 nginx 的结论 |
| `HccEarlyTwo.early_two_safe` | 第二个请求提前响应时的五种观察都是 `Safe`，去掉写方列表后是 `Gap` | 函数模型的状态；同样形状的状态由一次执行到达（`HccEarlyRun.run_safe`） |

<!-- entry theorems-lines 3623 -->

## 具体实现验证 IV-X-D3-B2-B：提前响应的端到端证据（IV831–IV860）

见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。结果 C，三个子项达到 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapNums.forwarded`、`HapNums.relayed_unfinished` | 每条后端消息由哪个客户端请求生成，写给该请求的响应从哪里读到；请求可以未完成 | 只用 HAProxy 的执行 |
| `NgxPlace.begins_at`、`NgxPlace.answers_message` | nginx 的第 `n` 个请求对象从第 `n` 条消息的开头开始，编号为 `n` 的响应按这条消息的方法生成 | 连接上是合法请求文本的前缀 |
| `HccWhose.whose`、`HccWhose.whose_apart` | 回传给客户端的每个响应，对应一个客户端请求、一条后端消息与 nginx 的一个生成事件；按编号而不是内容区分 | IV-O419、IV-O420b；`HccWhose.Scene` |
| `NgxOctets.took_once`、`NgxOctets.apart`、`NgxOctets.handed_rest` | 每个位置至多取走一次；取走与丢弃的区间不重叠；下一个请求得到其后的全部字节 | IV-O419、IV-O420b |
| `HccOctets.where_is`、`HccOctets.taken_was` | 当前正文剩余的每个字节恰好处于四种状态之一；已取走的字节只属于一个请求 | 同上 |
| `HccOctets.lost_came`、`HccOctets.closed_run` | 延迟关闭丢弃的字节确实到达过；关闭之后已有的归属记录不再改变，新的字节仍可能到达 | 函数模型 `HccEarly.egrun` |
| `HccEarlyRun.run_all`、`HccEarlyRun.lingers` | 两个请求都被提前回答的一次完整执行；失败关闭与延迟关闭 | 函数模型的运行 |
| `HccEarlyRun.run_safe`、`HccEarlyRun.run_whose` | 执行到达的状态在 HCC v1 中是 `Safe`；第二个响应的归属 | 同上 |
| `HccXLess.safe_reads`、`HccXLess.unread_not_safe` | HCC-X v0.1 的 `Safe` 要求每个被回答的请求都被完整读取 | 只涉及 HCC-X v0.1 的定义 |
| `HccXRun.run_seen` | 同一次执行的七个状态在 HCC-X v0.1 中的判定 | 具体执行 |
| `HccXSeen.begun_not_safe`、`HccXRun.closed_never_safe`、`HccXRun.lingers_never_safe` | 当前请求未读完时不是 `Safe`；带着未读正文关闭之后永远不是 `Safe` | 后两条限于见证的配置 |

<!-- entry theorems-lines 3624 -->

## 具体实现验证 IV-X-D3-B2-C：一般的 Safe（IV861–IV890）

见 [`iv-x-d3b2c.md`](iv-x-d3b2c.md)。结果 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccXSafe.never_viol` | 任意执行的任意时刻，观察都不是 `Viol` | `HccXSafe.Env`；内容符合 `HccXSeen.Views`；列出正在写的消息 |
| `HccXSafe.settled_safe`、`HccXSafe.safe_iff`、`HccXSafe.two_verdicts` | 观察是 `Safe`，当且仅当状态已完成；否则是 `Gap` | 同上，并且声明写方的列表完整 |
| `HccXSafe.views_there` | 符合条件的内容存在 | `HccXSafe.Env` |
| `HccXSafe.settled_means` | 已完成时没有读到一半的请求，消息全部写出并取得，响应全部读到，每个正文都已取完 | 同上 |
| `HccXSafe.settled_whose` | 已完成时写给客户端的每个响应属于哪个请求 | 同上 |
| `NgxSpans.life_place`、`NgxSpans.ip_place` | nginx 的第 `n` 个请求对象占据第 `n` 条消息；当前请求的读取从它的开头开始 | 连接上是合法请求文本的前缀 |
| `HapSpans.texts_now`、`HapSpans.made_whole` | HAProxy 的消息都非空，只有最后一条可以不完整；完整消息的内容来自哪个请求 | 只用 HAProxy 的执行 |
| `HccPlainRun.run_plain` | 先读完正文再回答的执行 | 函数模型的运行 |
| `HccXSafeWit.closed_stays_gap` | 带着未读正文关闭之后，域内的后续状态都是 `Gap` | 见证的配置；后续状态仍在域内 |
| `HccXSafeWit.verdicts`、`HccXSafeWit.f_apart` | 九个状态由一般定理得到的判定；内容相同的两个请求各自的响应 | 具体执行 |

<!-- entry theorems-lines 3624 -->

## 具体实现验证 IV-X-E1：完整两跳的转发一致性（IV891–IV920）

见 [`iv-x-e1.md`](iv-x-e1.md)。结果 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccTwoSafe.two_never_viol` | 任意执行的任意时刻，两跳观察都不是 `TViol` | `HccTwoFirst.Env2`；内容符合 `HccTwoSeen.Views1` 与 `HccXSeen.Views` |
| `HccTwoSafe.two_safe`、`HccTwoSafe.two_safe_iff`、`HccTwoSafe.two_hop_verdicts` | 整链是 `TSafe`，当且仅当状态已完成（`HccTwoSafe.Settled2`）；否则是 `TGap` | 同上 |
| `HccTwoSafe.two_views` | 两跳符合条件的内容存在 | `HccTwoFirst.Env2` |
| `HccTwoSafe.proxy_evidence` | 每条消息由哪个客户端请求生成，每个响应由哪个 nginx 响应转来，两者经由同一条消息相连，没有重复 | 同上 |
| `HccTwoSafe.converted`、`HccTwoSafe.converted_back` | 请求与响应的转发符合 HCC-X 的转换条件 | 同上 |
| `HccTwoFirst.first_never_viol`、`HccTwoFirst.first_safe` | 客户端到 HAProxy 一跳不是 `Viol`；已完成则 `Safe` | 同上 |
| `HccClient.client_matches` | 按 RFC 9112 读取的客户端，读出的响应就是写出的响应的前若干个 | 收到的字节是响应文本序列的前缀 |
| `HapTaken.taken_at`、`HapTaken.taking_at` | HAProxy 读取的位置就是客户端请求的位置 | 只用 HAProxy 的执行；后者需要 IV-O411 |
| `HccTwoSafe.rest_reached` | 第二跳已完成、响应都已写出时，客户端可以读出全部响应 | `HccXSafe.Env` 等 |
| `HccTwoWit.early_two`、`HccTwoWit.reuse_two`、`HccTwoWit.unread_gap` | 提前响应、正文丢弃与连接复用；内容相同的两个请求，以及对调记录后的 `TViol`；客户端没有读取时是 `TGap` | 具体执行 |

<!-- entry theorems-lines 3624 -->

## 具体实现验证 IV-X-FINAL：总报告（IV921–IV930）

见 [`iv-x-final.md`](iv-x-final.md)。这是引用 IV-X 的统一入口，所列定理已冻结。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccTwoFinal.two_hop_final` | 域内执行的任一状态：内容存在，两跳观察良构且无冲突，`TSafe` 当且仅当已完成，否则 `TGap`；转发记录正确 | `HccTwoFirst.Env2` 与执行模型的合同 |
| `HccTwoFinal.chain_of_hops`、`HccTwoFinal.hops_settled` | 域内两跳各自 `Safe`，当且仅当整链 `TSafe` | 同上 |
| `HccTwoFinal.hops_not_chain` | 两份观察只有转发记录不同，两跳都是 `Safe`，整链一个是 `TSafe`，一个是 `TViol` | 具体观察；后一份没有执行见证 |

<!-- entry theorems-lines 3624 -->

## 语义差分试点 IV-XI（IV931–IV940）

见 [`iv-xi.md`](iv-xi.md)。用户裁决：技术上记为 A（限静止状态），处置按 B。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaFinal.state_cover` | IV-X 的状态有一条 HF-X 加差分的执行，两跳观察与它的完全相等 | 状态静止（`HccTwoSafe.Settled2`）；`HccTwoFirst.Env2`；两侧角色愿意保持连接 |
| `DeltaTwo.two_safe` | HF-X 代理的任意执行是 `TSafe` | 连接普通而且静止，关联正确（`DeltaTwo.Straight`），转换保持含义（`DeltaTwo.Faithful`） |
| `DeltaFinal.state_safe` | IV-X 的静止状态在 v0.1 与 v0.2 判定下都安全，不用 IV-X 的安全定理 | 同第一行，不需要角色的条件 |
| `DeltaClauses.covered_iff` | 状态能被覆盖，当且仅当它静止 | `HccTwoFirst.Env2` |
| `DeltaFinal.part_front`、`DeltaFinal.part_back` | 正读到一条消息的一半时，没有任何 HF-X 执行的投影等于 IV-X 的观察 | 无 |
| `DeltaWit.crossed_run` | 线上相同的两条执行，一条 `TSafe`，一条把响应对调而是 `TViol` | 具体执行 |
| `DeltaChain.chain_covered` | IV-X 的一次运行被覆盖，对调它的转发记录之后没有差分执行与之相同 | 具体执行 |

## 差分执行语义 IV-XII-A（IV941–IV950）

见 [`iv-xii-a.md`](iv-xii-a.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaDuo.lead` | 一条连接的 HF-X 执行可以从原处延伸到任何以后的计数，两个方向都在内 | `DeltaDuo.Fits`、`DeltaDuo.Before`；与实现无关 |
| `DeltaUp.up_on`、`DeltaUp.up_shows` | HAProxy 到 nginx：执行随程序延伸，字节、请求、响应与读取等于程序的记录 | `HccTwoFirst.Env2`、`DeltaUp.Stays`、`DeltaUp.Followable` |
| `DeltaDown.down_on`、`DeltaDown.down_shows` | 客户端到 HAProxy：同上 | `HccTwoFirst.Env2`、`DeltaDown.DFollowable`；客户端只写所给的请求 |
| `DeltaBoth.two_on`、`DeltaBoth.two_fork` | 同一次运行中两条执行一起延伸，跨跳关联不变；不同的未来共用同一对前缀 | 以上两行的条件 |
| `DeltaBoth.linked` | 每个写给客户端的响应，在两条执行中的实例、它们的请求与消息，由实现的记录关联 | `HccTwoFirst.Env2` |
| `DeltaBoth.declared_actual`、`DeltaWhose.origin_only` | 最终响应的声明来源有实际来源的见证：从可达状态出发、恰好写出它的一步，内容由所标的事件读入该流对象；在给定状态与对象上来源唯一。没有说这一步属于给定的历史 | 可达；不含 1xx |
| `DeltaEnds.ends_order`、`DeltaEnds.declared_generated`、`DeltaEnds.committed_kept` | 生成、写出、承诺、读到、确认五类终点的次序，与随延伸的保持 | HF-X 执行；与实现无关 |
| `DeltaMute.shut_silent`、`DeltaMute.closed_silent`、`DeltaMute.late_interim` | HF-X 不能跟随的三种延伸 | 无 |
| `DeltaForkEx.four_futures` | 一个前缀，四种未来：正常完成、丢弃正文、连接复用、连接关闭 | HF-X 层的具体执行，文本取自实现模型 |
| `DeltaBothWit.both_early`、`DeltaBothWit.both_twins` | 实现的运行上，非静止状态有这样一对执行并能延伸；内容相同的两个响应保持分开 | 具体执行；移动的只是客户端 |

## 响应执行语义 IV-XII-B（IV951–IV960）

见 [`iv-xii-b.md`](iv-xii-b.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RplyPlus.path_down`、`RplyPlus.path_up` | 加上六个字段的运行，去掉字段后恰好是 IV-X 的运行；反过来每条 IV-X 的运行都由它得到 | 无另外条件 |
| `RplyLook.done_first`、`RplyPlus.looked_first` | 检查到终点之前没有终点；响应只在终点被检查到之后取走 | 可达 |
| `NgxShut.closed_quiet`、`RplyPlus.eof_closed`、`RplyPlus.ceof_closed` | 关闭之后不再写出；观察到关闭推出写方已关闭且字节全部到达 | 可达 |
| `DeltaPast.final_past`、`DeltaPast.interim_past` | 给定历史中，最终响应与 1xx 各由一步放进 HAProxy 的输出，由更早的一步读入同一个流对象，编号与记录相同；不含实际发送 | 任意给定历史；最终响应须标有来源 |
| `DeltaPast.read_once`、`DeltaPast.wrote_once` | 这样的读入与输出生成各只有一步 | 同上 |
| `DeltaReply.up_places`、`DeltaReply.up_looks` | HAProxy 读响应的位置与确认的终点，在 HF-X 执行中的位置 | `HccTwoFirst.Env2`，与该状态对应的执行 |
| `DeltaReply.down_places`、`DeltaReply.down_looks`、`DeltaReply.out_between` | 客户端同上；HAProxy 实际写出的位置在到达与生成之间 | 同上 |
| `DeltaReply.up_shut`、`DeltaReply.down_shut` | 写方关闭与观察到关闭可以接在执行末尾 | 同上；没有说之后还能延伸 |
| `DeltaReplyWit.both_move` | nginx 与 HAProxy 各自移动的五个非静止状态，同一对执行依次延伸 | 具体执行 |
| `DeltaReplyWit.places_apart`、`DeltaReplyWit.moments_apart` | 一个状态上写出 144、到达 25、检查 10、消费 0；nginx 已关闭而 HAProxy 尚未观察到，且从未声明关闭 | 具体执行 |

## 联合执行 IV-XII-C（IV961–IV970）

见 [`iv-xii-c.md`](iv-xii-c.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaShut.shut_on`、`DeltaSide.side_on` | 服务端关闭写方向、客户端观察到末尾之后，HF-X 执行仍能延伸到以后的计数 | `DeltaShut.Quiet`；与实现无关 |
| `DeltaSent.d_step`、`DeltaSent.u_step` | 程序走一步，这条连接的执行从原处延伸；写出按实际发送计，关闭之后也成立 | `HccTwoFirst.Env2`、`DeltaSent.DFol` 或 `DeltaSent.UFol` |
| `DeltaJoint.plain` | 加上六个字段的历史，去掉字段后是 IV-X 的历史，时刻单调对应 | 无另外条件 |
| `DeltaJoint.joint_there` | 每段给定历史有联合执行 | `DeltaJoint.Dom` |
| `DeltaJoint.joint_on`、`DeltaJoint.joint_fork` | 任意联合执行随历史延长，原有的事件、先后与来源不变；两个未来共用同一前缀 | 更长的历史在域内 |
| `DeltaJoint.prec_order`、`DeltaJoint.same_step_open` | 先后是严格偏序；同一步内两条连接上的事件没有先后 | 无 |
| `DeltaJoint.source_first` | 响应的生成事件严格晚于读到其来源的事件 | 同 `joint_there`；第 0 段以后 |
| `DeltaJoint.caused_past`、`DeltaJoint.joint_past_origins` | 联合执行的来源就是 `DeltaPast` 在同一历史中找到的读入与输出步骤，其间满足 `Kept` 或 `Queued`；读入严格早于生成 | 从初始状态开始的历史 |
| `DeltaJoint.source_first_start` | 同 `source_first`，对所有生成事件成立 | 从初始状态开始的历史，在域内 |
| `DeltaJoint.sent_later` | 每个发出的字节属于唯一一个已生成的响应，内容与位置相同 | 同 `joint_there` |
| `DeltaJoint.client_ends`、`DeltaJoint.proxy_ends` | 读方观察到末尾时，写方已关闭，写出的字节全部到达，此后不再增加 | 同 `joint_there` |
| `DeltaJoint.causes_same` | 一段历史的所有联合执行有相同的来源 | 给定历史 |
| `DeltaJointWit.joint_moves` | 非静止运行上的联合执行：一个响应分两次发出，一次发送含两个响应；来源对调就不是联合执行 | 具体执行 |

## 响应流式转发 IV-XII-D（IV971–IV980）

见 [`iv-xii-d.md`](iv-xii-d.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RplyPart.opens_more`、`RplyPart.part_at` | 后来的字节不改变头部与已转发的部分；每个字节属于头部文本，或等于正文对应位置的字节 | 分块除外 |
| `RplyPart.opens_whole` | 有长度的响应到齐时，等待与不等待写出相同的字节 | 同上 |
| `RplyStream.made_at`、`RplyStream.got_from` | 每个字节都存在一次到达该状态的执行，其中有一步生成它，依据在那一步之前已到达并检查过 | 任意可达状态；给定历史上的唯一性见 `DeltaFlowJoint.octet_step`；完整响应的来源另引 IV-XII-B/C |
| `RplyStream.delivered_stays` | 已生成、已发送、已收到的都保持 | 同上 |
| `RplyStream.whose_stays`、`RplyStream.told_late` | 归属在转发头部时决定，转发途中不变，完成时日志照此登记 | 同上 |
| `RplyStream.completes` | 全部转发之后，原模型一次读写到达相同的位置 | 有长度的响应，两侧未关闭 |
| `RplyStream.until_reads` | 关闭定界：看到关闭后，任何前面部分都读作完整响应 | 头部可以严格读回；没有组合见证 |
| `RplyStream.missing_told`、`RplyStream.cut_told` | 有长度：缺任何内容都不读成响应，看到关闭之前与之后都如此 | 头部可以严格读回；不表示客户端已观察到关闭 |
| `RplyStream.waits_too`、`RplyStream.steps_down` | 与原模型的关系 | 无另外条件 |
| `RplyStream.not_yet`、`RplyStream.old_waits` | 响应没有到齐时原模型读不了它，流式模型已有额外输出 | 正在转发 |
| `DeltaStream.next_fixed`、`DeltaStream.no_follower` | HF-X 写到一半时下一个字节已固定，无法同时承接两个不同的正文延伸 | 保持已输出字节、共同执行前缀与 `Unwritten` |
| `DeltaStreamJoint.stream_joint` | 流式执行继续时，存在原模型历史的延伸；它在域内时，已有的联合执行随之延伸 | 后半句以所构造的历史满足 `DeltaJoint.Dom` 为前提 |
| `DeltaStreamWit.two_ways` | 同一个转发到一半的状态，一条走到完成，一条走到上游提前关闭 | 具体执行 |

## 流式联合执行 IV-XII-E（IV981–IV990）

见 [`iv-xii-e.md`](iv-xii-e.md)。证明不依赖任何安全定义。条件“域内”指 `DeltaFlowJoint.SDom`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaGrow.grow_open`、`DeltaGrow.grow_append`、`DeltaGrow.grow_finish`、`DeltaGrow.grow_abort` | 一条连接的执行开始、增加、结束、放弃一个响应，并保持计数 | 协议层，不涉及实现 |
| `DeltaFlowOn.flow_on` | 流式执行的每一步，都由执行末尾接上的事件对应；其中的生成事件恰为 `marks_of` | 前后状态在 IV-X 的域内，且满足 `SFol` |
| `DeltaFlowJoint.sjoint_there`、`DeltaFlowJoint.sjoint_on`、`DeltaFlowJoint.sjoint_fork` | 给定历史有联合执行；随历史延长，原有部分不变；两种后续共用前缀 | 域内 |
| `DeltaFlowJoint.sjoint_shows`、`DeltaFlowJoint.exec_runs` | 执行中写出、到达、生成的内容等于实现状态中的；执行在 `SRun` 内 | 域内；生成的部分要求响应已进入执行 |
| `DeltaFlowJoint.way_open`、`DeltaFlowJoint.way_lost` | 正在转发的响应处于已开始；上游提前关闭时处于已中止；客户端连接出错时，正文已全部转发的已生成完，否则已中止 | 域内；响应已进入执行 |
| `DeltaFlowJoint.unseen_step`、`DeltaFlowJoint.done_unseen`、`DeltaFlowJoint.lost_unseen`、`DeltaFlowJoint.flow_count` | 响应进入执行之前没有增量生成事件；此前完成的以后一次生成，此前丢失的不再出现；执行中响应的个数 | `DeltaFlowJoint.flow_count` 要求域内 |
| `DeltaFlowJoint.octet_step`、`DeltaFlowJoint.sent_after` | 给定历史中每个输出字节恰有一个生成步骤，且早于发送它的步骤 | 域内；历史开始之后产生的字节 |
| `DeltaFlowJoint.decided_one`、`DeltaFlowJoint.decision_moment`、`DeltaFlowJoint.way_fixed` | 响应的来源与决定时刻唯一；决定时头部或整条消息已经到达并检查过；转发途中不变 | 域内 |
| `DeltaFlowJoint.exec_kept` | 延长时读取规则、配置与已有事件不变 | 指执行的规则；HAProxy 自己的规则在历史中 |
| `DeltaFlowWit.joint_two_ways` | 转发到一半的同一个联合执行，延长到完成与提前关闭两种后续 | 具体执行 |

## SD 2.0 事实提取 IV-XII-F（IV991–IV1000）

见 [`iv-xii-f.md`](iv-xii-f.md)。这里只有 `DeltaFactTR` 与它的见证引用 SD 2.0。条件“域内”指 `DeltaFlowJoint.SDom`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaFact.up_view_is`、`DeltaFact.down_view_is`、`DeltaFact.going_view_is` | 从联合执行读出的事实，等于由实现状态直接算出的值 | 域内 |
| `DeltaFact.facts_free`、`DeltaFactTR.facts_iv_free` | 同一历史的任意两个联合执行给出相同的事实 | 域内 |
| `DeltaFact.start_choice` | 已开始但没有发出字节的请求依赖选择 | 域内；没有响应正在生成，连接未关闭，前面的请求已全部发出，还有下一个请求 |
| `DeltaFact.facts_kept`、`DeltaFactTR.facts_iv_kept`、`DeltaFact.done_stays` | 历史延长时原有事实保留；已完成的事实以后仍成立 | 域内；两条历史前缀相同 |
| `DeltaFact.facts_linked`、`DeltaFact.gave_asked`、`DeltaFact.going_asked` | 每个响应的上游来源、转发关联与所答复请求的位置 | 域内 |
| `DeltaFact.going_source` | 正在转发的正文就是来自上游、已经到达的字节 | 域内 |
| `DeltaFact.took_put`、`DeltaFact.read_gave` | 完整读取的消息已从同一位置发送到同一终点，且已到达 | 域内；请求不为空 |
| `DeltaFact.going_last`、`DeltaFact.going_stopped`、`DeltaFact.stop_stays` | 正在转发、已生成完、已放弃互不代替 | 域内 |
| `DeltaFact.stays_http`、`DeltaFactTR.over_there` | 两条连接始终留在 HTTP；每个最终响应的交换在 HTTP 内结束 | 域内 |
| `DeltaFirm.framed_when` | 定界决定在来源所记录的时刻作出，此后不变 | 域内 |
| `DeltaFirm.same_decision`、`DeltaFirm.firm_response` | 方法与头部相同则决定相同；域内任意历史中，完整读完的定长响应在决定所给的位置结束 | 域内；定长响应 |
| `DeltaFirm.close_no_end`、`DeltaFirm.chunks_not_firm` | 以关闭结束的响应、分块响应在读完头部时没有强承诺 | 后者是一个具体头部 |
| `DeltaFactWit.facts_two_ways`、`DeltaFactTRWit.said_two_ways` | 转发到一半、正常完成、上游提前关闭三种情形的事实 | 具体执行 |

## 具体实现没有 SD 2.0 失步 IV-XIII（IV1001–IV1015）

见 [`iv-xiii-a.md`](iv-xiii-a.md)。条件“域内”指 `DeltaFlowJoint.SDom`；都在函数模型上，带 IV-X 的可信前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaNoDesync.haproxy_nginx_sd2_no_desync` | 实现历史的行为不构成 `TRUnits.Desync_u` | 域内 |
| `DeltaNoDesync.iv_core`、`DeltaNoDesync.iv_core_units` | 实现事实满足 SD 2.0 的五项核心，加上单位之后也满足 | 域内；`k_stray`、`k_out` 部分是空真 |
| `DeltaNoDesync.iv_backed` | 每个行为都有对应的声明（`TRTwice.Backed` 的十一项） | 域内 |
| `DeltaNoDesync.iv_sourced`、`DeltaCore.come_sourced` | 被消费的字节都由写方发出；已到达的字节都属于写方的某条消息 | 域内 |
| `DeltaSeen.seen_is`、`DeltaSeen.seen_laid` | 从实现状态直接读出的事实，等于任意联合执行上的事实，且消息位置、读写边界、交换身份、转发来源及关闭行为满足规定的结构一致性条件 | 域内 |
| `DeltaOwn.own_read`、`DeltaOwn.own_took` | 读取的事实等于读方自己的记录 | 域内 |
| `DeltaNoDesync.deeds_octet` | 写上线的每个字节都属于一条登记的消息；请求有编号，响应有所答复的请求 | 域内 |
| `DeltaNoDesync.deeds_took`、`DeltaNoDesync.deeds_read`、`DeltaNoDesync.deeds_passing` | 读完的消息与正在转发的响应都登记为行为，逐字节登记消费 | `deeds_read` 要求域内 |
| `DeltaNoDesync.deeds_behalf` | 转发的每个请求都登记了它所代表的客户端请求 | 域内 |
| `DeltaNoDesync.deeds_passed`、`DeltaNoDesync.deeds_passed_on` | HAProxy 的第 `p` 个响应由 nginx 的第 `m` 个响应生成，回答记录中的那个客户端请求；正在转发的响应开始发送后也是如此 | 域内 |
| `DeltaNoDesync.passed_only`、`DeltaNoDesync.passed_apart` | 对同一个下游响应没有登记别的来源或请求；两个响应即使内容相同，位置与来源也各不相同 | 域内 |
| `DeltaNoDesync.way_decided`、`DeltaNoDesync.way_waiting`、`DeltaNoDesync.passed_begun` | 已决定转发、仍在缓冲、已经开始三种情形中登记了什么 | 域内 |
| `DeltaNoDesync.deeds_halfway`、`DeltaNoDesync.halfway_agrees` | 读到一半的消息登记为开头部分，逐字节登记消费；写方在同一位置为同一交换写了消息 | `halfway_agrees` 要求域内 |
| `DeltaNoDesync.deeds_all_read`、`DeltaPlaces.read_all` | 读方自己的读取位置之前，每个字节都已登记 | 域内 |
| `DeltaNoDesync.took_request`、`DeltaNoDesync.took_response`、`DeltaNoDesync.unsent_is` | 消费由读方自己的记录决定；没有来源等价于超出写方已写出的长度 | 域内 |
| `DeltaNoDesyncWit.reused_deeds`、`DeltaNoDesyncWit.early_deeds`、`DeltaNoDesyncWit.stream_deeds` | 双请求与连接复用、提前最终响应、流式转发与上游提前关闭中登记的行为 | 具体执行 |

## 任意一对实现（IV-R1–IV-R6）

见 [`iv-pair-reuse.md`](iv-pair-reuse.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaReuse.no_desync_any` | 从事实得到的行为不构成 `TRUnits.Desync_u`；陈述与证明不使用任何实现的常量 | `DeltaLaid.Laid`；读到一半的请求与响应，写方在同一起点、为同一交换至少写出了这么多 |
| `DeltaGiveUp.no_desync_up` | 登记写方放弃没写完的请求之后，结论仍成立 | 同上；写方关闭之后不再写出字节 |
| `DeltaGiveUp.up_not_read` | 被放弃的请求没有被读方当作完整请求 | 同上 |

## 任意字节的客户端 IV-XIV-B（IV1027–IV1042）

见 [`iv-xiv-b.md`](iv-xiv-b.md)。条件“域内”指 `DeltaAnySafe.Wide`；都在函数模型上，带 IV-XIII 的可信前提与 IV-O444。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaAnySafe.any_no_desync` | HAProxy 到 nginx 一跳及转发、回传归属的行为不构成 `TRUnits.Desync_u`；客户端的请求方向没有登记，不作结论 | 域内 |
| `DeltaAnyText.texts_any` | HAProxy 写给 nginx 的每条消息恰好是严格语法的一个请求 | 转发的目标与 `Host` 合乎语法 |
| `DeltaTable.table_laid` | 有序且只增不改的表满足 `Laid` 的 18 个条款 | 无关实现 |
| `DeltaAnyRefuse.sound_w`、`DeltaAnyRefuse.on_w` | 实现状态的表有序，每一步只增不改，HAProxy 拒绝的情形在内 | 单个状态的域条件 |
| `DeltaAnyAll.all_octet`、`DeltaAnyAll.all_took`、`DeltaAnyAll.all_read`、`DeltaAnyAll.all_half`、`DeltaAnyAll.all_framed` | 两个程序写出的每个字节、读完或读到一半的每条消息都有登记 | 域内 |
| `DeltaAnyAll.all_behalf`、`DeltaAnyAll.all_passed`、`DeltaAnyAll.all_sources` | 每个转发的请求与响应都登记了来源；HAProxy 的响应要么来自 nginx，要么是拒绝时自己写的 | 域内 |
| `DeltaAnyAll.all_own`、`DeltaAnyAll.own_apart` | 拒绝时的响应登记了为哪个请求生成，没有登记为 nginx 响应的转发 | 域内 |
| `DeltaAnyOld.old_wide`、`DeltaAnyOld.old_facts`、`DeltaAnyOld.old_deeds`、`DeltaAnyOld.old_took`、`DeltaAnyOld.old_unsent` | IV-XIII 的执行域包含在新执行域中，事实与行为一致，客户端自己的行为除外 | `DeltaFlowJoint.SDom` 内 |
| `DeltaAnyStage.cm_marks` | 有一个解析器实例满足全部前提 | 具体实例 |
| `DeltaAnyWit.refused_run`、`DeltaAnyWit.refused_deeds`、`DeltaAnyWit.old_never` | 一个请求转发并应答之后，下一个被拒绝：nginx 没有收到它的字节；旧域中没有这样的状态 | 具体执行 |

## 总长未知的请求 IV-XIV-D1（IV1043–IV1052）

见 [`iv-xiv-d1.md`](iv-xiv-d1.md)。前五行与实现无关；后两行是 HAProxy 读取模型上的见证，不是 HAProxy + nginx 的安全结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaPend.no_desync_g` | 没有 SD 2.0 失步，含总长未知与被放弃的请求 | `Laid_g`；请求方向部分读取的对应（`Ask`）；响应方向部分读取的对应（`Rsp`）；关闭发送方向之后不再写出请求字节（`Stop`） |
| `DeltaPend.four_places`、`DeltaPend.given_up`、`DeltaPend.closed_sends_none` | 四个位置依次不减；放弃生成之后已生成的位置不变，关闭之后已写出的位置不变 | 同上；一个时刻只有一个发送进度 |
| `DeltaPend.places_in_order`、`DeltaPend.under_not_read` | 已消费、已写出、已生成、最终确定依次不减；被放弃的请求没有被读作完整 | 同上 |
| `DeltaPend.laid_embeds`、`DeltaPend.did_embeds_h`、`DeltaPend.no_desync_before` | 原有的事实、行为与无失步结论是其中一种情形 | `Laid` |
| `DeltaPend.did_g_more`、`DeltaPendTab.asked_up` | 历史延伸时，已登记的行为与请求保持 | 事实增加；表只增不改 |
| `DeltaPendTab.table_laid_g` | 有序且只增不改的表满足 `Laid_g` | `Sound_w`、`On_w` |
| `DeltaPendWit.unknown_reached`、`DeltaPendWit.over_there`、`DeltaPendWit.cut_there` | 总长未知的状态可达，并有三种后续：两种不同的总长，以及放弃 | 具体执行 |
| `DeltaPendWit.no_length` | 在那个时刻登记任何总长，都与其中一种后续矛盾 | 同上 |

<!-- entry theorems-lines 3624 -->

## 分块请求 IV-XIV-D2-A（IV1053–IV1062）

见 [`iv-xiv-d2.md`](iv-xiv-d2.md)。条件“域内”指 `DeltaChunkSafe.Cwide`，都在函数模型上，带 IV-XIV-B 的可信前提；分块请求是连接上的最后一个请求。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaChunkOut.out_whole`、`DeltaChunkOut.no_end_before`、`DeltaChunkHead.chunk_message` | HAProxy 写出的内容写完时恰好是一个请求，写完之前任何前段都不是 | 头部记录符合语法，由 `DeltaChunkRead.chunk_good` 给出 |
| `DeltaChunkRun.read_whole` | nginx 读完时，HAProxy 已写完，全部字节已到达，内容对应 | 域内 |
| `DeltaChunkContent.follows`、`DeltaChunkContent.content_same` | 交出的内容是已读内容的前段；nginx 读完时与 HAProxy 从客户端读到的相同 | 域内 |
| `DeltaChunkSafe.c_laid`、`DeltaChunkSafe.c_places` | 事实满足 `Laid_g`；四个位置依次不减 | 域内 |
| `DeltaChunkSafe.chunk_no_desync` | HAProxy 到 nginx 一跳，以及转发与回传的归属，没有 SD 2.0 失步 | 域内；客户端的请求方向不作结论 |
| `DeltaChunkSafe.c_embeds`、`DeltaChunkSafe.c_deeds_before` | IV-XIV-B 的历史是其中一种情形，行为相同 | `DeltaAnySafe.Wide` |
| `DeltaChunkAll.c_octet`、`DeltaChunkAll.chunk_took`、`DeltaChunkAll.chunk_half`、`DeltaChunkAll.chunk_behalf` | 写出的每个字节、每次读取与转发关系都有登记的行为 | 域内 |
| `DeltaChunkWit.both_ways` | 末尾没有决定的中间状态可达，有读完与被放弃两种后续 | 具体执行 |

## 分块请求之后的连接 IV-XIV-D2-B（IV1063–IV1072）

见 [`iv-xiv-d2b.md`](iv-xiv-d2b.md)。条件“域内”指 `DeltaSeqSafe.Swide`：一条保持的连接，任意有限个请求，按长度或分块。都在函数模型上，带 IV-XIV-B 的可信前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaSeqPut.seq_inv`、`DeltaSeqNow.text_now` | 写到服务器连接上的字节是若干完整请求依次排列，再加最后一个的前段 | 任意客户端字节 |
| `DeltaSeqAll.seq_took`、`DeltaSeqAll.seq_next` | nginx 读完的第 n 个请求就是 HAProxy 写出并已写完的第 n 个，下一个从它的末尾开始 | 域内 |
| `DeltaSeqAns.answers` | HAProxy 读到的第 k 个响应是 nginx 的第 k 个，属于同一个请求；含提前响应 | 域内 |
| `DeltaSeqSafe.s_laid`、`DeltaSeqSafe.seq_no_desync` | 事实满足 `Laid_g`；没有 SD 2.0 失步 | 域内；客户端的请求方向不作结论 |
| `DeltaSeqAll.seq_octet`、`DeltaSeqAll.seq_under`、`DeltaSeqAll.seq_half`、`DeltaSeqAll.seq_passed` | 写出的每个字节、正在转发的请求、读到一部分的请求与转发的响应都有登记的行为 | 域内 |
| `DeltaSeqWide.either_no_desync`、`DeltaSeqWide.either_embeds`、`DeltaSeqWide.either_same` | D2-A 的域与连续请求的域的并集没有失步，原有历史的行为相同 | 并集 |
| `DeltaChunkCut.exact_no_desync`、`DeltaChunkCut.cut_once` | 截断只在停止发送时登记，一个请求只有一个截断位置，仍没有失步 | `DeltaChunkSafe.Cwide` |
| `DeltaSeqWit.three_moments`、`DeltaSeqWit.and_given_up` | 正在传输的分块请求，之后两个请求在同一条连接上读完并得到响应，或者被放弃 | 具体执行 |
| `DeltaSeqWit.last_before` | D2-A 的域中，分块请求之后没有别的状态，所以上面的历史不在其中 | 一般定理 |

## 统一的执行 IV-XIV-D2-B2（IV1073–IV1084）

见 [`iv-xiv-d2b2.md`](iv-xiv-d2b2.md)。条件“域内”指 `DeltaMixSafe.Mwide`：在上一节的执行中，再加上随到随转发的响应与 HAProxy 自己的拒绝。都在函数模型上，带 IV-XIV-B 的可信前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaSeqPlace.chunk_place`、`DeltaSeqAll.seq_inside` | nginx 停在分块正文中间时，位置在同一个请求之内，已取出的内容是前段 | 请求符合严格语法；联合执行 |
| `DeltaClientChunk.chunks_same` | HAProxy 取出的块与严格语法的分块正文内容相同，trailer 从同一个字节开始 | 客户端写出严格语法的分块正文 |
| `DeltaClientRow.row_ends`、`DeltaClientRow.row_says`、`DeltaClientRow.row_part` | 任意有限个请求，HAProxy 读出的末尾与内容同客户端写出的一致，读到一半时是前段 | 严格语法，不是 `CONNECT`，一个 `Host`；可信前提 `TlrReads` |
| `DeltaMixJoint.mix_ngx` | 正在传输的响应是 nginx 的下一条，为当前请求写出，长度相同 | 域内 |
| `DeltaMixSafe.m_laid`、`DeltaMixSafe.mix_no_desync` | 事实满足 `Laid_g`；没有 SD 2.0 失步 | 域内；客户端的请求方向不作结论 |
| `DeltaMixSafe.mix_embeds`、`DeltaMixSafe.mix_deeds` | 上一节的执行是其中一种情形，按当前的提取，行为相同 | `DeltaSeqSafe.Swide` |
| `DeltaSeqBefore.deeds_split`、`DeltaSeqBefore.took_split`、`DeltaSeqBefore.unsent_same`、`DeltaSeqBefore.mixed_split` | 与 D2-B 合入时的提取相比，只多出 nginx 在分块正文内部时的部分读取；缺少来源的字节相同 | 同上 |
| `DeltaMixAll.mix_octet`、`DeltaMixAll.mix_took`、`DeltaMixAll.mix_going`、`DeltaMixAll.mix_own`、`DeltaMixAll.mix_passed` | 每个字节、读取、正在传输的响应、HAProxy 自己的响应与来源都有登记的行为 | 域内 |
| `DeltaMixWide.every_no_desync`、`DeltaMixWide.every_embeds`、`DeltaMixWide.every_same` | 与 D2-A 的域的并集没有失步，按当前的提取，原有历史的行为相同 | 并集 |
| `DeltaMixWit.three_moments` | 分块请求的响应传到一半，之后第二个请求得到响应，再之后 HAProxy 拒绝后续字节 | 具体执行 |

## 客户端实际接收 IV-XIV-D2-C1（IV1085–IV1095）

见 [`iv-xiv-d2c1.md`](iv-xiv-d2c1.md)。条件“域内”指 `DeltaRecv.Rwide`：上一节的执行，加上写出、到达、确认与两端的结束。都在函数模型上。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaRecv.r_laid`、`DeltaRecv.recv_no_desync` | 事实满足 `Laid_g`；已覆盖的后端通信及代理转发归属没有 SD 2.0 失步 | 域内；不限制客户端发送的字节；客户端的请求方向与客户端对响应的使用不作结论 |
| `DeltaRecv.recv_embeds`、`DeltaRecv.recv_deeds` | 上一节的执行是“全部立即送达”的一种，行为相同 | `DeltaMixSafe.Mwide` |
| `DeltaCliText.text_strict`、`DeltaCliRow.kept` | HAProxy 为 nginx 的响应写出的每条文本，按严格语法恰好是一条响应 | 联合执行；方法是 nginx 读到的方法 |
| `DeltaCliRow.read_sent` | nginx 读到的方法就是 HAProxy 写出的方法 | 联合执行 |
| `DeltaCliWalk.walk_row`、`DeltaCliWalk.half_row` | 客户端用自己的解析器走到的位置是某一条文本的开头，手里的部分属于这一条 | 每条文本对客户端的方法是一条严格合法的响应 |
| `DeltaCliRead.cli_part`、`DeltaCliRead.cli_no_desync`、`DeltaCliRead.cli_split` | 登记客户端的部分读取之后仍没有失步；多出的行为恰好是这些读取 | 域内；前提 `Tells` 与 `Own_ok` |
| `DeltaCliEnv.env_last` | 两个前提只需在最后一个状态成立 | 域内 |
| `DeltaRecvWide.each_no_desync`、`DeltaRecvWide.each_embeds`、`DeltaRecvWide.each_same` | 与 D2-A 的域的并集没有失步，原有历史的行为相同 | 并集 |
| `DeltaRecvWit.stops_half_way`、`DeltaCliReadWit.reads_in_part` | 第一条响应完整送达，第二条生成 40、写出 27、到达 7 字节后停止；两个前提都成立 | 具体执行 |

## 完整读取、分块响应与自产响应 IV-XIV-D2-C2（IV1096–IV1105，评审为 B+）

见 [`iv-xiv-d2c2.md`](iv-xiv-d2c2.md)。条件“域内”同上一节，步骤中增加了分块响应。都在函数模型上。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaRespText.one_chk`、`DeltaRespText.chk_strict` | HAProxy 恰好读到 nginx 的分块响应的末尾，内容相同；它写出的文本是一条严格合法的响应 | 不是 `HEAD`、204、304 |
| `DeltaRespPart.read_in` | 只读到一部分时，取出的内容是 nginx 写出内容的前段 | 同上 |
| `DeltaMixJoint.now_in` | 正在传输的响应，读到的位置在 nginx 的同一条响应之内；分块时内容是前段，读完时是全部 | 联合执行 |
| `DeltaClose.no_desync_w`、`DeltaCliWhole.close_step` | 字节全部生成的响应记为已结束，完整读取可以登记 | 事实满足 `Laid_g`；联合执行 |
| `DeltaCliWhole.whole_there`、`DeltaCliWhole.whole_no_desync` | 客户端读完的一条恰好是 HAProxy 的一条响应，属于它数到的请求；没有失步 | 域内；前提 `Tells` 与 `Own_ok` |
| `DeltaCliWhole.whole_keeps` | D2-C1 登记的行为全部保留；字节全部生成的响应不再记为已放弃 | 同上 |
| `DeltaRespWide.lengths_only` | nginx 没有以分块回答时，HAProxy 不在分块响应之内 | `DeltaMixSafe.Mwide` |
| `DeltaRespWit.chunks_whole`、`DeltaRespWit.chunks_cut` | 分块响应部分转发、转发完整、中途停止 | 具体执行 |
| `DeltaCliWholeWit.reads_both` | 客户端完整读取第一条响应，第二条读到一部分 | 具体执行 |
| `DeltaOwnText.shipped_ok`、`DeltaOwnText.cut_strict` | 默认的 21 条错误消息合法；按方法省略正文之后，对该方法是一条合法响应 | 无 |
| `DeltaOwnText.own_from` | 前提 `Own_ok` 由源码中的写法推出 | `Own_made`、`Same_meth`、`No_head` |
| `DeltaOwnWit.head_refused`、`DeltaOwnText.head_rest` | 由连接直接拒绝的 `HEAD`：客户端方向的消息边界失步；剩余字节不能被读成响应 | 具体执行；后一条是一般定理 |

## 客户端、HAProxy 与 nginx 按 SD 2.1：DELTA-IV-C（含 IV1106–IV1111，评审为 A−）

见 [`delta-iv-c.md`](delta-iv-c.md)。都在函数模型上，一条客户端连接，一条上游连接。条件“可达”指联合执行的任意可达状态，带文中列出的可信前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HcUp.up_duties` | HAProxy 与 nginx 之间的连接满足 `ConnDuty.Duties` 的五项义务 | 可达 |
| `HcUp.up_reached` | 每个可达状态都属于 `ConnBook.runs`，与五项义务分开证明 | 可达 |
| `HcUp.up_conn` | 用程序自己的来源记录构成的 SD 2.1 连接没有失步 | 可达 |
| `HcUp.read_is` | 完整读取与正在进行的读取合起来，是 nginx 写出内容的一个前段 | 可达 |
| `HcHop.hop_link` | 两条连接、转发对应与来源都在一次 `TRLink.JRun` 执行的登记之内（`Registers`） | 可达；`Cut_same` |
| `HcHop.hop_only` | 失步当且仅当客户端对响应边界的看法与 HAProxy 不同 | 同上 |
| `HcHop.strict_safe` | 没有失步，也没有错误归属 | 同上；客户端按语法读取；`Tells` 与 `Own_ok` |
| `HcCut.row_cut` | `Cut_same` 成立 | 客户端写出合法请求；`TlrReads` |
| `HcCut.strict_client` | 没有失步，也没有错误归属 | 客户端读写都符合语法；`Own_row`、`TlrReads` |
| `HcHop.head_hop` | 自产响应的正文在客户端看来不属于这条响应时：响应边界失步，请求方向没有失步，归属正确 | 可达；`Cut_same`；客户端在头部之后结束响应 |
| `HcWit.normal_link`、`HcWit.head_link` | 正常响应与 IV-F43 各一条可达历史，模型参数全部给出 | 具体执行 |
| `DeltaMethRow.row_tells`、`DeltaMethRow.row_env` | HAProxy 发出的方法就是客户端对应请求的方法，`Tells` 成立 | 客户端写出合法请求 |
| `DeltaCarryNgx.through_whole` | nginx 接受的请求与客户端写出的对应请求，方法、目标、正文与双方都保留的字段相同 | 同上 |
| `DeltaCarryNgx.through_part` | nginx 只读到一部分正文时，它是客户端正文的前段 | 同上；同一串客户端字节上，不存在 HAProxy 拒绝这个分块正文的执行 |
| `HcThere.asked_there`、`HcThere.whole_there`、`HcThere.part_there` | HAProxy 日志中的每个编号都对应客户端写出的一个请求；上面两条因此不是空真 | 客户端写出合法请求，HAProxy 收到的不超过这些请求 |
