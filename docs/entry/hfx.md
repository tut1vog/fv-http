<!-- HTTP 执行语义 HF-X：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1492 -->

- **HTTP 执行语义 HF-X-I（HFX01–HFX10），已通过评审。** HTTP/1.1 一条连接两端的通信执行历史。`HFXRun.XRun` 在 HF 的双端步骤 `JStep` 上记录事件，每个事件带着所指动作的全部条件，因此历史里的事件都确实发生过（`HFXEvents.xrun_authentic`）；不以 `Steady` 为准入条件；去掉事件得到原来的运行（`HFXRun.xrun_jrun`），原来的每条运行都能补上事件并保留具体路径（`HFXRun.xlift`、`HXRead.jtr_xrun`）。请求与响应各有实例记录，提前响应并入响应组前后是同一实例（`HFXInst.early_kept`），连接自己的 408 不归于任何请求（`HFXInst.idled_alone`）。应用于 HS610：在以指定客户端响应读取事件结束的执行上，额外满足五个条件，即可重新建立它的条件性结论（`HXTail.tail_run_noviol_own`）；原来的十八项运行前提中十四项推出、两项由定义成立、两项不再需要。见 [`hf-x-i-v1.md`](hf-x-i-v1.md)。

<!-- entry results-main 1493 -->

- **代理双连接执行历史 HF-X-II（HFX11–HFX20），评审有条件通过，整改已完成。** 一个代理与它的各条连接共用一条执行历史（`HFXProxy.PRun`）。为谁生成（`HFXHops.GeneratedFor`）、代理取用了哪一条（`HFXHops.SelectedByProxy`）、客户端记在谁名下（`HFXHops.DeliveredAs`）分别从不同一方的事件读出，定义里不要求三者对得上；对得上与对不上的两条执行在所有连接上可以完全相同，所以只看连接事件无法判定配对是否正确（`HFXPairEx.wire_blind`、`HFXPairEx.no_wire_test`）。`HFInterleave`、REF 参考代理与 RT 的每条执行都有这样的历史（`HFXLink.interleave_history`、`HXRef.joint_history`、`HXRt.exec_history`）。另外区分了响应的生成、写出、到达与读取，每个读到的字节都能追到写出它的事件和所属消息（`HFXOctets.over_origin`）。见 [`hf-x-ii-v1.md`](hf-x-ii-v1.md)。

<!-- entry results-main 1494 -->

- **中止、重置与未完成通信 HF-X-III（HFX21–HFX30），评审有条件通过，整改已完成。** 在合法执行上区分两两互斥的三种事实：已完成、永远不会发生（`HFXEnds.Never`）、仍可能发生（`HFXEnds.Open`）。请求已写出而对端没有读取就关闭（`HFXEnds.Unread`）、读取之后没有回答就关闭（`HFXEnds.Answerless`）、写出终止时只写了一部分（`HFXEnds.never_written`）都成为历史事实，执行怎样继续都不改变；前两种情形客户端一侧的状态可以完全相同（`HFXEndsEx.same_client`）。仅凭连接事实和一般的代理规则推不出代理已经放弃一条消息，因此放弃单独记录（`HFXFate.LRun`、`HFXFate.Kept`）；放弃时请求是否已经完整接收（`HFXWhole.Forsaken`）、放弃响应时声明的请求是否正确（`HFXWhole.Faithful`）各是单独的性质。RT 含流重置与源站关闭的每条执行都有这样的历史，事件次序与响应来源保持（`HXRtAbort.cut_history`、`HXRtAbort.cut_generated`）。安全判定不在其中。

<!-- entry results-main 1495 -->

- **HTTP/2 通信执行与流生命周期 HF-X-IV（HFX31–HFX40），评审通过。** 一条 HTTP/2 连接的执行历史，精确到帧与字节：生成、写出、到达、读取四个事件，连接、流、消息、帧各有身份（`HFXH2Wire.WRun`）。消息的正文是连接上若干个互不相邻的区间，字段由头块按此前所有流留下的压缩表解码得到（`HFXH2Msg.body_source`、`HFXH2Msg.block_source`）；在两端对帧解释一致的执行里，完整读到的消息就是对端在同一条流上生成的同编号消息（`HFXH2Msg.delivered_said`）；解释一致写在执行规则里，两端各自合规时由 HF-X-V 推出。END_STREAM、RST_STREAM、GOAWAY 与连接结束各自终止不同的动作，「永远不会」与「仍可能」推广到单条流（`HFXH2Ends.over_step`、`HFXH2Ends.never_got`）。REF 的 HTTP/2 双端封闭系统、RT 的中止与放弃都已接入（`HXRefH2.closed_wire`、`HXRtUnits.cut_units`、`HXRtSettled.desk_history`）。HTTP/2 下游、HTTP/1.1 上游的代理使用与 HF-X-II 相同的联合历史；流标识保证响应交给哪条流，不保证它原本为谁生成（`HFXH2PairEx.same_frames`、`HFXH2PairEx.stream_wrong`）。见 [`hf-x-iv-v1.md`](hf-x-iv-v1.md)。

<!-- entry results-main 1496 -->

- **HTTP/2 独立解释与压缩状态一致性 HF-X-V（HFX41–HFX50），预评审原则通过，待代码级复审。** 去掉 HF-X-IV 执行规则里「读方与说方理解相同」的要求，让两端各自解释（`HFXH2Free.IRun`）。两端各自遵守 HTTP/2 分帧与 HPACK，可靠传输下，双方成功解释的共同字节前缀具有一致的帧边界和字段含义（`HFXH2Free.consistent`）；合规条件只谈一端自己的字节。含义是否一致只取决于从初始表开始、按次序、每个头块都解码；SETTINGS 容量不同步与自身限制只会造成拒绝，不会读错（`HFXH2Same.same_prefix`、`HFXH2Tables.next_frame`）。两端流状态的时差从不构成错误，条件是 GOAWAY 编号不上升（`HFXH2Accept.can_read`）。两端各自合规的执行逐事件就是 HF-X-IV 的执行，因此那里的来源结论不再依赖解释一致的假设（`HFXH2Into.into_wire`）。漏解一个被丢弃的头块会使后面的请求被静默读错（`HFXH2FreeEx.skipped`）。见 [`hf-x-v-v1.md`](hf-x-v-v1.md)。

<!-- entry results-main 1497 -->

- **HTTP/3 独立通信执行与 QPACK 一致性 HF-X-VI（HFX51–HFX60），评审有条件通过，整改已完成。** 两端从第一版起各自解释每条 QUIC 流上的原始字节，各有自己的限制、表容量与 QPACK 状态；QUIC 只以「按流有序、无丢失」的传输契约出现（`HFXH3Free.XRun`）。写方合规、读方合规时，读方在每条流上读到的单元是写方写出的前若干个；再加上两个附加充分条件，即同一方向的编码器与解码器最大容量相同、插入计数窗口 `CountWindow` 成立，读方解出的字段就是写方想表达的字段（`HFXH3Life.consistent3`）。两个条件各有表级见证（`HFXH3Need.capacity_matters`、`window_matters`）；没有证明合规执行会违反它们，也没有证明它们不可消除，能否由两端合规推出是开放命题 HFX-O1、HFX-O2。REF 的 QPACK 联合模型中，待处理的字段段满足局部的 `Window`（`HXH3Ref.ref_window`）；REF 完整执行上的 `CountWindow` 尚未建立。流的结束不改变 QPACK 状态，放弃的流仍欠 Stream Cancellation（`HFXH3Life.cancel_owed`）。见 [`hf-x-vi-v1.md`](hf-x-vi-v1.md)。

<!-- entry results-main 1498 -->
- **HTTP/3 两端合规推出 QPACK 解释一致 HF-X-VII（HFX61–HFX70），评审接受 B 类结论，整改已完成。** HF-X-VI 的两个附加条件都已消去。`CountWindow` 由一个 QPACK 方向的联合不变式推出（`HFXH3Joint.count_window`），另需读方的一条义务 `Final`：放弃一条流之后不再读它（RFC 9204 §2.2.2.2）。没有这一条，存在满足其余全部前提（含 SETTINGS 对容量的绑定）、却交付另一个字段的完整执行（`HFXH3JointEx.final_needed`），所以这是 `In_` 的形式化遗漏（B 类）。同一方向的最大容量由 SETTINGS 推出相等（`HFXH3Cap.capacity_agrees`），双向一致是 `HFXH3Cap.consistent_both`。解释一致依赖 Increment 不高估已处理的插入数，不依赖反馈及时或充分。0-RTT 中记住的容量非零时，容量一致依赖服务器的 §3.2.3 义务。没有找到协议层面的证伪。见 [`hf-x-vii-v1.md`](hf-x-vii-v1.md)。

<!-- entry results-main 1499 -->
- **HF-X 收尾与接口冻结 HF-X-VIII（HFX71–HFX80），总验收通过，HF-X 全线冻结。** 静态表阶段不需要任何附加条件：容量为 0 的写方与任意容量的合规读方解释一致（`HFXH3Static.static_consistent`），写方第一条指令之前的执行都是这样（`static_phase`），静态执行可以提升为宣告容量下的写方（`static_lifts`），整条执行满足宣告容量下的 `Out` 时由 HF-X-VII 的定理覆盖；处理 SETTINGS 之前不发指令（HFX-O3b）与具体实现的容量切换留给实现符合性验证。HTTP/2 与 HTTP/3 的独立端点合规谓词有了同一形式（`HFXConform.h2_both`、`h3_both`）。解释一致不推出此刻已交付（有限前缀见证 `HFXConform.agree_without_delivery`），也不推出代理链上的响应归属。给 HS、SD-II、SD-TR 的稳定接口与开放命题见 [`hf-x-viii-v1.md`](hf-x-viii-v1.md)。

<!-- entry results-proved 1692 -->

- HF-X-I：带事件的 HTTP/1.1 双端执行，其擦除、提升与前缀性质；执行中每个事件的动作条件都在当时成立，反过来由这样的事件组成的序列就是执行（`HFXEvents.xrun_iff`）；消息实例记录与状态一致；在 `SteadyT`、`Framings` 与 `reads` 之下，客户端读到的每条响应的区间就是服务器生成的同组同次序实例的区间（`HXRead.read_gen`），去掉条件有反例执行（`HXRead.cross_apart`）；在以读取连接自己的 408 结束、满足 `HXTail.TailRun` 的执行上重新建立 HS610 的条件性结论（`HXTail.tail_facts`、`HXTail.tail_run_noviol_own`）。全部不含公理。

<!-- entry results-proved 1693 -->

- HF-X-II：联合历史向每条连接的投影、擦除与提升；代理发出的每条请求与每条响应都有来源记录，来源在它之前已经取用；`HFInterleave.aligned` 由历史推出（`HFXLink.history_aligned`）；两条连接各自有序时，代理的选择是唯一没有保证的一环（`HXPair.chain`）；没有写完的消息，对端不会越过它的最后一个字节（`HFXOctets.stopped_unwritten`），但可能把它读成一条较短的完整响应（`HFXOctetsEx.cut_short`）。全部不含公理。

<!-- entry results-proved 1694 -->

- HF-X-III：一条 HTTP/1.1 连接上八类动作的终止条件，终止之后不再出现（`HFXEnds.over_run`）；一条连接上不可能的事，在整个代理的任意继续中仍不可能（`HFXFate.up_never`）；`RTAbort.Run` 的每条执行都有历史（`HXRtAbort.cut_history`），丢弃之后又使用的执行不满足 `HFXFate.Kept`（`HXRtAbortEx.used_after_drop`）；RT 十二条中止执行结束时上游连接的状态（`HXRtAbortEx.twelve_histories`）；满足 `CorrectAbort` 的执行，丢弃记录的请求归属正确（`HXRtFaithful.correct_faithful`）；对一切命题的三分穷尽等价于排中律，因此没有采用（`HFXWhole.cover_classical`）。全部不含公理。

<!-- entry results-proved 1695 -->

- HF-X-IV：带帧与字节的 HTTP/2 双端执行，去掉帧得到流级执行（`HFXH2Wire.wire_units`）；读到的帧就是对端所说的前若干帧（`HFXH2Wire.records`）；读方在一条流上保留的内容是对端所说内容的开头（`HFXH2Msg.kept_said`）；一条流的重置不改变其他已打开的流（`HFXH2Ends.streams_apart`）；`RefH2Pair.closed` 的每条运行、`RTAbort.Run` 的 HTTP/2 一侧、`RTSettled` 的每条执行都有这样的历史，后者还遵守放弃并且归属忠实（`HXRtSettled.desk_history`）。

<!-- entry results-proved 1696 -->

- HF-X-V：两个独立的 HPACK 解码器读同样的帧，含义与之后的压缩表相同（`HFXH2Same.same_frames`）；两端按各自一侧的 SETTINGS 历史采用容量时，解码器完全相同（`HFXH2Tables.same_sizes`）；说方能说的下一项读方总能接受（`HFXH2Accept.can_read`）；两端各自合规的执行与 `HFXH2Wire.WRun` 的双向关系（`HFXH2Into.into_wire`、`HFXH2Into.from_wire`）。全部不含公理。

<!-- entry results-proved 1697 -->

- HF-X-VI：两端独立的 HTTP/3 执行中，各流读到的单元是写出单元的前缀（`HFXH3Plays.units_agree`）；同一串指令建成的两张动态表只差最大容量（`HFXH3Table.built_alike`）；Required Insert Count 在窗口内还原正确（`HFXH3Table.window_back`）；等待当且仅当插入计数不足（`HFXH3Life.wait_iff`）。全部不含公理。

<!-- entry results-proved 1698 -->
- HF-X-VII：两端独立合规、读方放弃流后不再读、容量由 SETTINGS 绑定时，HTTP/3 两个方向的字段解释一致（`HFXH3Cap.consistent_both`）；`CountWindow` 是定理而非前提（`HFXH3Joint.count_window`）。全部不含公理。

<!-- entry results-proved 1699 -->
- HF-X-VIII：HTTP/2 与 HTTP/3 两端各自合规时，两个方向都解释一致（`HFXConform.h2_both`、`h3_both`）；HTTP/3 交付的字段写在交付之前（`HFXConform.h3_origin`）；静态表阶段无附加条件（`HFXH3Static.static_phase`）。全部不含公理。

<!-- entry theorems-lines 3892 -->

## HTTP 执行语义 HF-X-I（HFX01–HFX10）

见 [`hf-x-i-v1.md`](hf-x-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXRun.xrun_jrun`、`HFXRun.xlift`、`HFXRun.xlift_from` | 带事件的执行与 HF 的运行互相转换，提升可以接在给定前段之后 | 无 |
| `HXRead.jtr_xrun`、`HXRead.xrun_jtr` | 转换保留逐步的状态与标签 | 无 |
| `HFXRun.xstep_jstep`、`HFXEvents.xrun_authentic`、`HFXEvents.authentic_xrun` | 每个事件所指动作的条件在发生时成立，且该步就是那条 HF 规则；由这样的事件组成的序列是执行 | 无 |
| `HFXEvents.no_false_event` | 没有把读头部记成越过字节、没有零长度的越过响应、没有「未结束」的结束事件 | 无 |
| `HFXInst.gens_layout`、`HFXInst.gens_one` | 生成的响应实例就是服务器各组，文本首尾相接为已写与待写的字节，一个位置只有一个实例 | 无 |
| `HFXInst.early_kept`、`HFXInst.answer_new` | 提前响应并入响应组前后是同一实例，回答时只生成其后的响应 | 无 |
| `HFXInst.idled_alone`、`HFXInst.dropped_not_taken`、`HFXInst.closed_unsent` | 连接自己的 408 不对应已提交的请求；被放弃的请求不会再被提交；客户端关闭后没发完的请求不会发完 | 无 |
| `HXRead.steady_begun`、`HXRead.begun_steady` | `Steady` 对执行的要求就是连接自己的 408 在同编号请求开始之后生成 | 无 |
| `HXRead.read_gen` | 读取区间等于同组同次序的生成区间 | `SteadyT`、`Framings`、`reads` |
| `HXRead.cross_apart` | 有一条执行，客户端记录的读取区间不属于任何生成的响应 | 宽松档客户端 |
| `HXTail.tail_facts` | 以客户端读取连接自己的 408 结尾的执行，给出前段、两侧事实与布局事实 | `TailRun` |
| `HXTail.tail_run_noviol_dom`、`HXTail.tail_run_noviol_own` | 在满足 `TailRun` 的执行上重新建立 HS610 的条件性结论，状态表由执行算出；后者的域直接使用执行自己的服务器路径 | `TailRun`、`DomRange`、`HCCI(strip)`、`Agree` |
| `HXEx.after_run`、`HXEx.after_run_noviol` | 上一条的条件在 HS516 的执行上全部成立，状态表与手写的相同 | 实例 |
| `HXEx.early_run` | 先写 100、再读正文、再回答的执行，全程两个实例 | 实例 |

<!-- entry theorems-lines 3893 -->

## 代理双连接执行历史 HF-X-II（HFX11–HFX20）

见 [`hf-x-ii-v1.md`](hf-x-ii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXProxy.down_proj`、`HFXProxy.up_proj`、`HFXProxy.erase`、`HFXProxy.lift` | 联合历史在每条连接上的部分是该连接的执行；去掉代理动作得到连接的交错执行，反过来都能补上历史 | 无 |
| `HFXProxy.send_cause`、`HFXProxy.give_cause`、`HFXProxy.records_kept` | 来源记录所指的事情在它之前发生，执行继续时记录不变 | 无 |
| `HFXHops.one_origin`、`HFXHops.one_client` | 取用的响应与客户端读到的响应各对应至多一个生成实例 | 无 |
| `HFXHops.cut_off`、`HFXHops.never_answered`、`HFXHops.shut_gives` | 连接结束后，没读完的响应、没得到回答的请求保持原状；停止写出后不再给出响应 | 无 |
| `HFXHops.sent_once` | 上游的一条请求最多由下游的一条请求做成 | 无 |
| `HFXPairEx.crossed`、`HFXPairEx.wire_blind`、`HFXPairEx.no_wire_test` | 有一条严格错配的执行，与正确配对的执行在所有连接上完全相同；没有只看连接的性质与 `HFXHops.Paired` 等价 | 实例 |
| `HFXLink.interleave_history`、`HFXLink.history_aligned` | `HFInterleave.run` 的每条运行都有历史；`aligned` 由历史推出 | 后者需要 `Proper` |
| `HFXOctets.put_origin`、`HFXOctets.got_origin`、`HFXOctets.over_origin` | 写出、到达、读取的字节依次追到此前的写出事件与所属消息 | 无 |
| `HFXOctets.stopped_unwritten`、`HFXOctets.origin_kept` | 写方停止后没写完的消息永远不完整；字节的来源在执行继续时不变 | 无 |
| `HFXOctetsEx.cut_short` | 以关闭定界的响应没写完就关闭，客户端读成一条完整响应 | 实例 |
| `HXRt.exec_history`、`HXRt.exec_mispaired` | RT 的每条执行都有历史，事件表逐项同序相等；RT 的错配就是历史上的错配 | 无 |
| `HXRef.joint_history`、`HXRef.ref_pairs` | 参考代理的每条执行都有覆盖全部连接的历史，响应读自只为同一条请求服务的连接 | 参考代理 |
| `HXPair.chain` | 上下游两侧各自的归属都正确，剩下的一环是代理的选择 | 两条连接各自满足 `InOrder` |

<!-- entry theorems-lines 3894 -->

## 中止、重置与未完成通信 HF-X-III（HFX21–HFX30）

见 [`hf-x-iii-v1.md`](hf-x-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXEnds.over_step`、`HFXEnds.over_run` | 已终止的动作保持终止，并且不再出现 | 无 |
| `HFXEnds.shut_over`、`HFXEnds.gone_over`、`HFXEnds.client_closed_over`、`HFXEnds.end_seen_over` | 停止写出、完全关闭、客户端关闭、看到结束各自终止哪些动作 | 无 |
| `HFXEnds.never_stays`、`HFXEnds.done_stays`、`HFXEnds.open_not_never` | 已完成、永远不会、仍可能两两互斥；「永远不会」在执行继续时不变，「已完成」在命题自身保持时不变 | 合法执行；`done_stays` 需要 `Stays` |
| `HFXEnds.unread_stays`、`HFXEnds.answerless_stays`、`HFXEnds.settled` | 未读即关闭、读后未答、部分写出与到达的事实不再改变 | 相应动作已终止 |
| `HFXEndsEx.same_client` | 请求未读就关闭与读后未答就关闭，客户端一侧状态相同 | 实例 |
| `HFXFate.up_never`、`HFXFate.down_never` | 一条连接上不可能的事，在整个代理的任意继续中仍不可能 | 无 |
| `HFXFate.kept_leave`、`HFXFate.kept_drop` | 放弃的消息只在放弃之前被用过 | `Kept` |
| `HFXEndsEx.sent_after_all` | 客户端关闭之后，代理仍可转发它的请求 | 实例 |
| `HFXStatus.unconsumed_stays`、`HFXStatus.given_up_stays` | 「从未消费」与「读过请求头后放弃正文并已回答」在执行继续时不变 | 读取已终止 |
| `HFXStatus.disposed_stays`、`HFXStatus.left_unsent` | 代理对请求的取用、转发、回答、放弃四项记录保持不变；放弃过的请求不会再被转发 | 后者需要 `Kept` |
| `HFXWhole.held_whole`、`HFXWhole.complete_arrived`、`HFXWhole.left_when` | 完整接收与实际读取事件的关系；放弃分为完整接收之前与之后两种 | 下游为 HTTP/1.1 |
| `HFXWhole.forsaken_facts`、`HFXWhole.forsaken_stays`、`HFXWhole.may_send` | 完整接收后放弃并遵守，则不会再被转发；没有放弃时仍可能转发 | `Kept`；`may_send` 另有前提 |
| `HFXWholeEx.idle_left_early`、`HFXWholeEx.whole_after_left` | 未转发、未回答且已放弃，仍不说明完整接收后才放弃 | 实例 |
| `HXRtFaithful.correct_faithful`、`HXRtFaithful.wrong_label` | `RTAbort` 的丢弃记录归属正确的条件，以及归属错误的执行 | `CorrectAbort`；后者为实例 |
| `HFXWhole.three_cover`、`HFXWhole.cover_classical` | 三种事实在可判定时穷尽；无条件穷尽等价于排中律 | 前者需要可判定性 |
| `HXRtAbort.cut_history` | `RTAbort.Run` 的每条执行都有历史，事件与通知逐项同序相等 | 无 |
| `HXRtAbort.cut_relay`、`HXRtAbort.cut_fwd`、`HXRtAbort.cut_fail`、`HXRtAbort.cut_generated` | 中止之后，回答、转发与上游生成的来源仍与记录一致 | 无 |
| `HXRtAbort.not_kept`、`HXRtAbortEx.used_after_drop` | `RTAbort` 允许使用已丢弃的响应，这样的执行有不满足 `Kept` 的历史 | 后者为实例 |
| `HXRtAbortEx.twelve_histories`、`HXRtAbortEx.untaken_unread`、`HXRtAbortEx.half_cut`、`HXRtAbortEx.early_cut` | RT 十二条中止执行结束时上游连接的状态与终止事实 | 实例 |

<!-- entry theorems-lines 3895 -->

## HTTP/2 通信执行与流生命周期 HF-X-IV（HFX31–HFX40）

见 [`hf-x-iv-v1.md`](hf-x-iv-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH2Wire.records`、`HFXH2Wire.read_cause`、`HFXH2Wire.read_extracts` | 读到的帧依次就是对端所说的帧，此前已生成、写出并到达；HF 的解析器在到达的字节上切出同一帧 | 无 |
| `HFXH2Wire.wire_units` | 帧级执行去掉帧与字节是流级执行 | 无 |
| `HFXH2Wire.frame_there`、`HFXH2Wire.frames_apart` | 帧在连接上的字节区间；一个字节至多属于一个帧 | 无 |
| `HFXH2Wire.cut_unread` | 发现连接结束时没有到齐的帧，此后不会在那里被读到 | 无 |
| `HFXH2Unit.opened_once` | 一条流至多打开一次 | 无 |
| `HFXH2Msg.block_source`、`HFXH2Msg.body_source` | 字段来自哪些帧的头块、按哪张压缩表解码；正文来自哪些字节区间 | 无 |
| `HFXH2Msg.kept_said`、`HFXH2Msg.delivered_said` | 保留的内容是对端所说的开头；完整读到的消息就是对端生成的同一条 | 无；执行要求读方与说方对同一帧理解相同 |
| `HFXH2Ends.over_step`、`HFXH2Ends.over_never` | 已终止的动作保持终止，并且不再出现 | 无 |
| `HFXH2Ends.fin_over`、`HFXH2Ends.reset_over`、`HFXH2Ends.bye_over`、`HFXH2Ends.stop_over` | END_STREAM、RST_STREAM、GOAWAY、停止写出各自终止哪些动作 | 无 |
| `HFXH2Ends.streams_apart`、`HFXH2Ends.goes_on` | 一条流的事不改变其他已打开的流；GOAWAY 不改变已打开的流 | 前者需要该流已打开 |
| `HFXH2Ends.never_got`、`HFXH2Ends.reset_never_got` | 没有读完就关闭或重置的流，这一端永远读不完它的消息 | 无 |
| `HFXH2Ex.interleaved`、`HFXH2Ex.table_shared` | 两条请求的帧交错；字节相同的帧含义不同 | 实例 |
| `HFXH2Ex.answered_early`、`HFXH2Ex.last_words`、`HFXH2Ex.cut_short` | 请求结束前的完整响应；GOAWAY 之后仍读完在途请求；帧中途断开 | 实例 |
| `HFXH2Front.h2_origin`、`HFXH2Front.right_delivered` | HTTP/2 客户端读到的响应能追到代理的决定与来源；代理选择正确时，它是上游为同一条流的请求读到的 | 后者需要 `Right2` |
| `HFXH2PairEx.either_run`、`HFXH2PairEx.same_frames`、`HFXH2PairEx.stream_wrong` | 有一条错配的执行，与正确配对的执行在所有连接上完全相同 | 实例 |
| `HXRefH2.closed_wire`、`HXRefH2.closed_execution` | REF 双端封闭系统的每条运行都有帧级历史，每条流的消息内容与两端程序的记录一致，两个方向的字节数相等 | REF 的两个程序；字节部分只是计数 |
| `HXRtUnits.cut_units`、`HXRtUnits.cut_never` | `RTAbort` 的 HTTP/2 一侧是流级执行；已关闭而没有读完的流永远读不完 | 无 |
| `HXRtSettled.desk_history`、`HXRtSettled.desk_unsent` | `RTSettled` 的每条执行都有遵守放弃、归属忠实的历史；放弃的请求不会转发 | 后者的继续需要 `Kept` |

<!-- entry theorems-lines 3896 -->

## HTTP/2 独立解释与压缩状态一致性 HF-X-V（HFX41–HFX50）

见 [`hf-x-v-v1.md`](hf-x-v-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH2Free.consistent` | 读方理解的各帧就是说方所说的前若干帧 | `SenderConforms`、`ReceiverConforms`，各自只谈一端 |
| `HFXH2Free.read_octets`、`HFXH2Free.same_cuts` | 读到的字节是写出字节的开头；两端切出的帧相同 | 后者需要两端合规 |
| `HFXH2Same.same_block`、`HFXH2Same.same_frames`、`HFXH2Same.same_prefix` | 两个独立解码器读同样的头块或帧，含义与之后的表相同 | 两者都接受；限制与容量可以不同 |
| `HFXH2Tables.same_sizes` | 两端解码器完全相同，包括允许的容量与尚欠的更新 | 两端合规，并按 `Sized` 采用容量 |
| `HFXH2Tables.next_frame` | 说方的下一帧，读方能解码，或只因自己的整数与字符串限制而拒绝 | 同上 |
| `HFXH2Accept.can_read` | 流级执行中，说方所说的下一项读方总能接受 | 说方的 GOAWAY 编号不上升 |
| `HFXH2Into.no_stream_error` | 读方能解出的下一帧，它的流状态总能接受 | 两端各自 `Behaves`，GOAWAY 编号不上升 |
| `HFXH2Into.into_wire`、`HFXH2Into.into_run` | 两端各自合规的执行，去掉拒绝后逐事件就是 `HFXH2Wire.WRun` | 两端各自 `Behaves` |
| `HFXH2Into.from_wire` | `HFXH2Wire.WRun` 的执行都是两端各自合规的执行 | 确认的容量在 32 位之内 |
| `HFXH2Refuse.conforms_own`、`HFXH2Refuse.behaves_own` | 一端是否合规只由它自己的事件决定 | 无 |
| `HFXH2Refuse.into_prefix`、`HFXH2Refuse.refused_quiet` | 拒绝前后两段分别对应；拒绝之后不再读取 | 前者需要两端各自 `Behaves` |
| `HFXH2Refuse.one_reason` | 同一时刻至多一种拒绝原因属实 | 无 |
| `HFXH2Refuse.refused_for_limits` | 属实的拒绝只可能来自读方自己的限制 | 两端 `Punctual`，GOAWAY 编号不上升 |
| `HFXH2FreeEx.skipped` | 读方漏解一个被丢弃的头块，后面的请求被读成另一条，没有错误 | 实例，读方不合规 |
| `HFXH2FreeEx.too_early`、`HFXH2FreeEx.too_late`、`HFXH2FreeEx.own_limits` | 容量提前或推迟采用、自身限制都只造成拒绝 | 实例 |
| `HFXH2FreeEx.last_goes_up` | GOAWAY 编号上升时，第二个 GOAWAY 不能被读取 | 实例 |
| `HFXHeadAt.headed_span`、`HFXHeadAt.given_up_span` | HTTP/1.1 服务器读过请求头而后放弃的请求，请求头占输入中的一段原始字节，起点是服务器停下的位置 | 后者需要 `HFXStatus.GivenUp` |

<!-- entry theorems-lines 3897 -->

## HTTP/3 独立通信执行与 QPACK 一致性 HF-X-VI（HFX51–HFX60）

见 [`hf-x-vi-v1.md`](hf-x-vi-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Free.read_octets` | 每条流上读到的字节是对端写出字节的开头 | `XRun` |
| `HFXH3Free.xrun_det`、`HFXH3Free.no_more_after_fin`、`HFXH3Free.no_more_after_reset` | 执行确定；FIN 与复位之后不再写 | `XRun` |
| `HFXH3Units.same_units` | 同一串字节，两种限制切出的单元互为前缀 | 两者都切得出 |
| `HFXH3Table.built_alike`、`HFXH3Table.same_entry_either` | 同一串指令建成的两张表只差最大容量，条目一致 | 无 |
| `HFXH3Table.window_back`、`HFXH3Table.same_parse`、`HFXH3Table.same_fields` | 插入计数在窗口内时 Required Insert Count 还原正确，字段段与字段一致 | 同一方向两端最大容量相同 |
| `HFXH3Plays.units_agree` | 读方在每条流上读到的单元是写方写出的前若干个 | 写方 `Out`、读方 `In_`，限制与容量各自任意 |
| `HFXH3Plays.fields_agree`、`HFXH3Life.consistent3` | 读方交付的字段就是写方用对应 HEADERS 帧想表达的字段 | 另加两个充分条件：同一方向两端最大容量相同与 `CountWindow` |
| `HFXH3Life.wait_iff`、`HFXH3Life.wait_resolves` | 等待当且仅当插入计数不足，读到足够指令后结束 | 无 |
| `HFXH3Life.one_reason3` | 同一时刻至多一种拒绝理由属实 | 无 |
| `HFXH3Life.lanes_quiet`、`HFXH3Life.frames_keep` | 流的结束、复位、STOP_SENDING 与 GOAWAY 等非 HEADERS 帧不改变 QPACK 状态 | 无 |
| `HFXH3Life.cancel_owed`、`HFXH3Life.abandon_forgets` | 放弃一条流时欠 Stream Cancellation；之后该流无待交付字段段 | 前者需要动态表容量非零 |
| `HFXH3Ex.example_agrees`、`HFXH3Ex.waits_first` | 一条执行：读方先等待，读完指令后解出原来的字段 | 实例 |
| `HFXH3Need.capacity_matters`、`HFXH3Need.window_matters` | 最大容量不同或计数越出窗口时，同一字段块被静默读成另一字段 | 实例，表与字段块层面 |
| `HXH3Ref.ref_window`、`HXH3Ref.ref_agrees` | REF 的 QPACK 联合模型中，待处理的字段段满足局部的 `Window`，对端若解出字段就是原来的字段 | REF-X 的 `RefH3Joint.joined`，字段段在待处理集合中；不是 `XRun` 上的 `CountWindow` |

<!-- entry theorems-lines 3898 -->

## HTTP/3 两端合规推出 QPACK 解释一致 HF-X-VII（HFX61–HFX70）

见 [`hf-x-vii-v1.md`](hf-x-vii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Joint.jinv_run` | 一个 QPACK 方向的联合不变式 `JInv` 在执行的每一步保持 | `XRun`，写方 `Out`、读方 `In_` 容量相同，另一方向两端合规，`Final` |
| `HFXH3Joint.count_window` | `CountWindow` 成立 | 同上 |
| `HFXH3Joint.consistent_independent` | `Consistent3` 成立，不再以 `CountWindow` 为前提 | 同上 |
| `HFXH3JointEx.final_needed` | 读方放弃流后再读时，满足 `consistent_settled` 其余全部前提的执行交付另一个字段 | 实例 |
| `HFXH3Cap.capacity_agrees` | 写方采用的最大容量等于读方在 SETTINGS 中宣告的值 | 另一方向两端合规 |
| `HFXH3Cap.consistent_settled`、`HFXH3Cap.consistent_both` | 容量各自由执行中的 SETTINGS 绑定时，一个方向或两个方向都解释一致 | `Announces`、`Adopts`、`Final` |
| `HFXH3Cap.remembered_agrees` | 0-RTT 中，服务器履行 §3.2.3 的义务时，记住的非零容量等于宣告的容量 | 显式前提 `Remembered` |

<!-- entry theorems-lines 3899 -->

## HF-X 收尾与接口冻结 HF-X-VIII（HFX71–HFX80）

见 [`hf-x-viii-v1.md`](hf-x-viii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Static.static_consistent` | 容量为 0 的写方与任意容量的合规读方解释一致 | `XRun`、`Out`（容量 0）、`In_` |
| `HFXH3Static.before_instructions`、`HFXH3Static.static_phase` | 写方第一条指令之前等同容量 0，这段执行解释一致 | 两端各自合规 |
| `HFXH3Static.static_lifts` | 容量为 0 的写方也扮演任意容量的 `Out` | 无 |
| `HFXConform.h2_both` | HTTP/2 两个方向都解释一致 | 两端 `H2Conforms` |
| `HFXConform.h3_both`、`HFXConform.h3_origin` | HTTP/3 两个方向都解释一致；交付的字段写在交付之前 | 两端 `H3Conforms`（弱于 RFC 对阻塞流的要求，合规请用 `HFXBudget.H3Budgeted`） |
| `HFXConform.agree_without_delivery` | 解释一致而尚未交付任何字段的执行前缀 | 实例；不涉及最终交付 |

<!-- entry limitations-scope 3792 -->

- **HTTP 执行语义（HF-X-I）**：只覆盖一条 HTTP/1.1 连接的两端，协议切换之后的字节、代理、HTTP/2 与 HTTP/3 不在内。HS610 的条件性结论只在以指定读取事件结束、且满足五个条件（`HXTail.TailRun`）的执行上重新建立，不等于在任意执行上与原定理等价；其中「408 在同编号请求开始之后生成」在 `DomRange` 内是否必需尚未判定；`HCCI(strip)` 与 `Agree` 未处理。请求的消费与提交在 HF 里是同一步，这里没有拆开。

<!-- entry limitations-scope 3793 -->

- **代理双连接执行历史（HF-X-II）**：历史本身允许任何选择，不保证响应归属正确。消息的文本在生成时一次确定，不支持流式生成。三个关系只对两侧都是 HTTP/1.1 的执行定义，HTTP/2 下游由 HF-X-IV 另外定义，RT 的 HTTP/2 下游没有字节。边收边发的单条响应（`HFRelayFlow`）、协议切换之后的字节没有接入；RT 的中止与重置由 HF-X-III 接入。`HXPair.chain` 要求两条连接各自满足 `InOrder`，它在 `DomRange` 内是否成立尚未判定。

<!-- entry limitations-scope 3794 -->

- **中止与未完成通信（HF-X-III）**：这一轮的终止事实只针对 HTTP/1.1 连接，HTTP/2 见 HF-X-IV。`HFXEnds.Over` 是动作终止的充分条件，没有证明必要。`HFXEnds.Open` 只说明存在一种合法的继续，没有活性、公平性或超时。放弃转发（`LLeave`）的执行来源是 `RTSettled`（HF-X-IV 接入）；放弃响应时声明的请求在一般执行里可以是错的，只对 `RTAbort` 给出了正确的条件。服务器一次取走整个正文，部分读取只能精确到请求头。与 IV-X 关闭案例的对照只比较形状，不是精化。是否安全不在本线判定。

<!-- entry limitations-scope 3795 -->

- **HTTP/2 通信执行（HF-X-IV）**：执行要求读方与说方对同一帧理解相同，两端压缩表不同步而解出不同字段的情形不在其中。两端各自合规时这条要求由 HF-X-V 推出（`HFXH2Into.into_wire`）。流量控制、SETTINGS 的内容、优先级、并发流数与服务器推送没有写入执行；「永远不会」的结论对遵守它们的执行仍成立，「仍可能」的结论没有检查它们。单独引用 `HFXH2Msg.delivered_said` 不能论证 HTTP/2 本身排除语义失步，需要与 HF-X-V 一起引用。GOAWAY 只是声明，与实际是否处理请求没有关联。REF 接到帧级，RT 的 HTTP/2 一侧没有字节，只接到流级。`HXRefH2.closed_execution` 的字节部分只说计数相等，不能单独解释成字节序列相等。引用范围见报告第八节。响应内容在代理作出决定时一次确定，不支持流式生成。只有 HTTP/2 下游、HTTP/1.1 上游；HTTP/2 上游与 HTTP/3 不在内。是否安全不在本线判定。

<!-- entry limitations-scope 3796 -->

- **HTTP/2 独立解释（HF-X-V）**：解释一致是对两个合规端点的结论，不说明任何真实实现合规；合规以 HF 的解码器为准，没有另外证明编码算法。`IRefuse` 的理由只是记录，是否属实由 `HFXH2Refuse.Justified` 判断。拒绝不影响已成功读取的部分，拒绝之后的连接终止与代理处理不在内。流量控制、并发流数、优先级、服务器推送引起的错误不在内。只覆盖一条连接的两端，不涉及转换到 HTTP/1.1 之后的理解。传输假定可靠。

<!-- entry limitations-scope 3797 -->

- **HTTP/3 独立执行（HF-X-VI、HF-X-VII）**：解释一致不再以 `CountWindow` 或共享的容量为前提，但用到两条一端自己的义务：读方放弃一条流之后不再读它（`HFXH3Joint.Final`，从 RFC 9204 §2.2.2.2 的操作含义提取，没有独立的 MUST NOT），以及写方采用读方 SETTINGS 中宣告的最大容量（`HFXH3Cap.Announces`、`Adopts`，§3.2.3）；另依赖 Increment 不高估已处理的插入数，依据是 §2.1.4 与指令语义，没有 BCP 14 关键词；不依赖反馈及时（§2.2.2.3）或充分（§4.4.3 的小写 should）。0-RTT 中记住的容量非零时，容量一致依赖服务器的 §3.2.3 义务，保留为前提；记住的容量为零时，切换前是静态阶段，切换后用宣告的容量（HF-X-VIII，`HFXH3Static.static_phase`、`static_lifts`）。`Out` 不检查处理 SETTINGS 之前不发编码器指令（§3.2.3，HFX-O3b），这是单端合规义务，不影响一致，转交实现符合性验证；具体实现中的容量切换同样由实现侧证明（HFX-O5 条件闭合）。HTTP/2 的消息交付来源需要 `HFXH2Into.Behaves` 与 `WRun`，不能只凭 `HFXConform.H2Conforms` 引用。任意真实实现满足这些合规谓词、跨代理的响应归属正确，都不在 HF-X 内。REF 的完整执行没有逐事件映射到 `XRun`（HFX-O4，暂缓）。QUIC 只以传输契约出现，流控制、丢包恢复不在内。拒绝之后的连接终止、服务器推送、优先级与扩展帧不在内。

<!-- entry roadmap-done 2292 -->
| HTTP 执行语义 HF-X-I（HFX01–HFX10），已通过评审 | HTTP/1.1 双端执行的事件、消息实例、提前响应、连接级事件，与 `STRun` 和响应区间的关系，应用于 HS610。后续：HTTP/2、HTTP/3、代理与统一接口 | [`hf-x-i-v1.md`](hf-x-i-v1.md) |

<!-- entry roadmap-done 2293 -->
| 代理双连接执行历史 HF-X-II（HFX11–HFX20），评审有条件通过，整改已完成 | 代理与各条连接的联合历史，生成、取用、送达三个独立关系，字节来源，接入 `HFInterleave`、REF 与 RT。后续：HTTP/2、HTTP/3 与统一接口 | [`hf-x-ii-v1.md`](hf-x-ii-v1.md) |

<!-- entry roadmap-done 2294 -->
| 中止、重置与未完成通信 HF-X-III（HFX21–HFX30），评审有条件通过，整改已完成 | 已完成、永远不会、仍可能三种执行事实；放弃的记录；接入 RT 含中止的执行；对照 RT 十二条执行与 IV-X 的关闭案例。HTTP/2 下游按字节读取由 HF-X-IV 完成 | [`hf-x-iii-v1.md`](hf-x-iii-v1.md) |

<!-- entry roadmap-done 2295 -->
| HTTP/2 通信执行与流生命周期 HF-X-IV（HFX31–HFX40），评审通过 | 帧与字节级的 HTTP/2 双端执行；消息的多区间来源与压缩表依赖；流级的终止事实；接入 REF 双端封闭系统、`RTAbort` 与 `RTSettled`；H2→H1 统一接口与错配执行。解释一致的来源由 HF-X-V 完成 | [`hf-x-iv-v1.md`](hf-x-iv-v1.md) |

<!-- entry roadmap-done 2296 -->
| HTTP/2 独立解释与压缩状态一致性 HF-X-V（HFX41–HFX50），预评审原则通过，待代码级复审 | 两端各自解释的执行；解释一致由两端各自合规推出；拒绝与读错的区分；流状态时差不构成错误；与 `WRun` 的双向关系；漏解头块的静默读错。后续：HTTP/3 执行语义 | [`hf-x-v-v1.md`](hf-x-v-v1.md) |

<!-- entry roadmap-done 2297 -->

| HTTP/3 独立通信执行与 QPACK 一致性 HF-X-VI（HFX51–HFX60），评审有条件通过，整改已完成 | 按 QUIC 流原始字节的两端独立执行；两端各自的 QPACK 状态；单元一致与字段一致；等待、拒绝与读错的区分；Stream Cancellation 义务；REF 联合模型的局部 `Window`；两个附加充分条件的表级见证。后续（HF-X-VII）：开放命题 HFX-O1（容量一致）、HFX-O2（由两端合规推出 `CountWindow`） | [`hf-x-vi-v1.md`](hf-x-vi-v1.md) |

<!-- entry roadmap-done 2298 -->

| HTTP/3 两端合规推出 QPACK 解释一致 HF-X-VII（HFX61–HFX70），评审接受 B 类结论，整改已完成 | `Out` 与 `In_` 对照 RFC 9204 的审计；一个方向的联合不变式与 `CountWindow` 的推导；读方 `Final` 义务的执行级见证；由 SETTINGS 推出的容量一致；双向一致定理；A–E 裁决（B）。后续（HF-X-VIII）：HFX-O3（1-RTT 中读到 SETTINGS 之前不用动态表）、HFX-O5（0-RTT 中零记忆容量的静态编码与切换）；HFX-O4（REF 完整执行投影到 `XRun`）暂缓 | [`hf-x-vii-v1.md`](hf-x-vii-v1.md) |

<!-- entry roadmap-done 2299 -->
| HF-X 收尾与接口冻结 HF-X-VIII（HFX71–HFX80），总验收通过，HF-X 全线冻结 | 静态表阶段与切换边界；统一的独立端点合规谓词；消息来源；解释一致、完整交付与响应归属的关系；稳定引用接口；开放命题与可信边界；HF-X 总验收。冻结后只做维护 | [`hf-x-viii-v1.md`](hf-x-viii-v1.md) |

<!-- entry architecture-relations 7352 -->
| HF 连接 → HF-X 执行历史 → HS 运行级条件定理 | 已证：`HFXRun.XRun` 每步是事件所指的那条 `HFConn.JStep` 规则，`SORead.STRun` 是满足 `HXRead.SteadyT` 的执行，在满足 `HXTail.TailRun` 的执行上重新建立 HS610 的条件性结论；执行层不依赖安全定义 | `theories/HFXRun.v`、`theories/HFXEvents.v`、`theories/HFXInst.v`、`theories/HXRead.v`、`theories/HXTail.v`、`theories/HXEx.v` | 归属定理需要 `SteadyT` 与 `Framings` |

<!-- entry architecture-relations 7353 -->
| HF-X 执行历史 → 代理联合历史 → `HFInterleave`、REF、RT | 已证：每条连接上的部分是 `HFXRun.XRun`；`HFInterleave.run`、`RefRelayJoint.Joint`、`RTSys.Exec` 的每条执行都有历史；执行层不依赖安全定义 | `theories/HFXProxy.v`、`theories/HFXHops.v`、`theories/HFXLink.v`、`theories/HFXOctets.v`、`theories/HXRef.v`、`theories/HXRt.v`、`theories/HXPair.v` | 响应归属正确不在定义中，是历史上的性质 |

<!-- entry architecture-relations 7354 -->
| 代理联合历史 → 终止事实 → RT 含中止的执行 | 已证：连接上不可能的事在代理的任意继续中仍不可能；`RTAbort.Run` 的每条执行都有历史；执行层不依赖安全定义 | `theories/HFXEnds.v`、`theories/HFXFate.v`、`theories/HFXStatus.v`、`theories/HFXWhole.v`、`theories/HXRtAbort.v`、`theories/HXRtFaithful.v`、`theories/HXRtAbortEx.v` | 放弃是记录，是否遵守是另外的性质 |

<!-- entry architecture-relations 7355 -->
| HF 的 HTTP/2 帧、压缩与流状态 → HTTP/2 执行历史 → 代理联合历史、REF、RT | 已证：帧级执行去掉帧是流级执行；`HFXH2Front.h2_front` 是代理下游接口的实例；`RefH2Pair.closed`、`RTAbort.Run`、`RTSettled` 的执行都有历史；执行层不依赖安全定义 | `theories/HFXH2Unit.v`、`theories/HFXH2Ends.v`、`theories/HFXH2Wire.v`、`theories/HFXH2Msg.v`、`theories/HFXH2Front.v`、`theories/HXRefH2.v`、`theories/HXRtUnits.v`、`theories/HXRtSettled.v` | 读方与说方对同一帧理解相同；流标识不保证响应的来源正确 |

<!-- entry architecture-relations 7356 -->
| 两端独立解释的 HTTP/2 执行 → HTTP/2 执行历史 | 已证：两端各自合规的执行，去掉拒绝后逐事件就是 `HFXH2Wire.WRun`，反向也成立；解释一致不再是假设；执行层不依赖安全定义 | `theories/HFXH2Same.v`、`theories/HFXH2Free.v`、`theories/HFXH2Tables.v`、`theories/HFXH2Accept.v`、`theories/HFXH2Into.v`、`theories/HFXH2Refuse.v`、`theories/HFXH2FreeEx.v` | 两端各自合规；反向需要确认的容量在 32 位之内 |

<!-- entry architecture-relations 7357 -->

| 两端独立解释的 HTTP/3 执行 → HF 的 HTTP/3 帧与 QPACK | 已证：两端各自用 HF 的规则读写时，单元一致；同一方向最大容量相同且计数在窗口内时字段一致；执行层不依赖安全定义与 REF | `theories/HFXH3Free.v`、`theories/HFXH3Units.v`、`theories/HFXH3Table.v`、`theories/HFXH3Plays.v`、`theories/HFXH3Life.v` | 写方 `Out`、读方 `In_`；字段一致另加两个充分条件：同一方向最大容量相同与 `CountWindow` |

<!-- entry architecture-relations 7358 -->
| 两端各自合规的 HTTP/3 执行 → QPACK 解释一致 | 已证：联合不变式推出 `CountWindow`；SETTINGS 推出同一方向的容量一致；两个方向都解释一致；执行层不依赖安全定义与 REF | `theories/HFXH3Joint.v`、`theories/HFXH3Cap.v`、`theories/HFXH3JointEx.v` | 读方 `Final`；容量由 `Announces`、`Adopts` 绑定；0-RTT 依赖服务器义务 |

<!-- entry architecture-relations 7359 -->
| HF-X 各轮执行 → HS、SD-II、SD-TR | 已证：HTTP/2 与 HTTP/3 的独立端点合规谓词统一为 `HFXConform.H2Conforms`、`H3Conforms`，两端合规推出双向解释一致；静态表阶段无附加条件；执行层不依赖安全定义与 REF | `theories/HFXConform.v`、`theories/HFXH3Static.v` | 解释一致不推出完整交付与响应归属；稳定接口见 `hf-x-viii-v1.md` 第六节 |

<!-- entry guide-paths 8612 -->
- 想从一条执行得到请求、响应与归属的事实：读 [`hf-x-i-v1.md`](hf-x-i-v1.md)（HF-X-I）。先读第五节看应用于 HS610 时各项前提的去向；定义从 `theories/HFXRun.v` 的 `xev`、`Occurs` 与 `XRun` 读起，再读 `theories/HFXInst.v` 的四张记录表，最后读 `theories/HXTail.v` 的 `TailRun` 与 `tail_facts`。

<!-- entry guide-paths 8613 -->
- 想分清代理中「为谁生成、代理选了哪条、交给了谁」：读 [`hf-x-ii-v1.md`](hf-x-ii-v1.md)（HF-X-II）。先读第三节的三个关系与 `theories/HFXPairEx.v` 的 `paired`、`crossed`、`wire_blind`，再读 `theories/HFXProxy.v` 的 `pev` 与 `PStep`；字节来源从 `theories/HFXOctets.v` 读起。

<!-- entry guide-paths 8614 -->
- 想知道连接关闭或流重置之后还可能发生什么：读 [`hf-x-iii-v1.md`](hf-x-iii-v1.md)（HF-X-III）。先读第二节与第七节的两张表，再读 `theories/HFXEnds.v` 的 `Over`、`Never`、`Unread` 与 `theories/HFXEndsEx.v` 的具体执行；RT 的对应从 `theories/HXRtAbort.v` 的 `cut_history` 读起。

<!-- entry guide-paths 8615 -->
- 想知道 HTTP/2 上一条消息由哪些帧、哪些字节组成，流怎样结束：读 [`hf-x-iv-v1.md`](hf-x-iv-v1.md)（HF-X-IV）。先读第二节与第五节的表，再读 `theories/HFXH2Ex.v` 的具体执行；定义从 `theories/HFXH2Unit.v` 的 `UStep`、`theories/HFXH2Wire.v` 的 `WStep` 读起，H2→H1 从 `theories/HFXH2Front.v` 的 `HStep` 读起。

<!-- entry guide-paths 8616 -->
- 想知道 HTTP/2 两端对同一条连接的理解何时一定相同、何时会静默读错：读 [`hf-x-v-v1.md`](hf-x-v-v1.md)（HF-X-V）。先读第四节与第六节的表，再读 `theories/HFXH2Free.v` 的 `IStep`、`SenderConforms` 与 `consistent`；反例从 `theories/HFXH2FreeEx.v` 的 `skipped` 读起，与 HF-X-IV 的关系从 `theories/HFXH2Into.v` 的 `Behaves` 读起。

<!-- entry guide-paths 8617 -->

- 想知道 HTTP/3 两端对同一条连接的理解何时一定相同、QPACK 在什么条件下会静默读错：读 [`hf-x-vi-v1.md`](hf-x-vi-v1.md)（HF-X-VI）。先读第四节与第八节的表，再读 `theories/HFXH3Plays.v` 的 `Out`、`In_` 与 `fields_agree`；表级见证从 `theories/HFXH3Need.v` 读起，REF 的情形从 `theories/HXH3Ref.v` 读起。

<!-- entry guide-paths 8618 -->
- 想知道 HTTP/3 两端只靠各自遵守 RFC 9204 能否保证理解一致，缺了哪条义务会读错：读 [`hf-x-vii-v1.md`](hf-x-vii-v1.md)（HF-X-VII）。先读第一节的审计表与第八节的裁决，再读 `theories/HFXH3Joint.v` 的 `JInv`、`Final` 与 `count_window`；反例从 `theories/HFXH3JointEx.v` 的 `final_needed` 读起，容量从 `theories/HFXH3Cap.v` 的 `capacity_agrees` 读起。

<!-- entry guide-paths 8619 -->
- 想在下游证明中引用 HF-X：读 [`hf-x-viii-v1.md`](hf-x-viii-v1.md)（HF-X-VIII）。先读第六节的稳定接口表与第五节三种性质的关系，再读 `theories/HFXConform.v` 的 `H2Conforms`、`H3Conforms`、`h2_both` 与 `h3_both`；静态表阶段从 `theories/HFXH3Static.v` 的 `static_phase` 读起。

<!-- entry results-main 1500 -->
- **对称的上游执行语义与接收方结束事件 HF-X-IX（HFX81–HFX92），评审通过，HF-X 恢复冻结。** 应 SD-2.0-IX 的需求恢复扩展，全部新增，已冻结的定义与定理不变。代理的上游一侧经接口 `HFXBack.back` 接入，与下游的 `front` 对称；合并执行 `HFXBack.BRun` 适用于任意的下游与上游，HTTP/1.1、HTTP/2、HTTP/3 各有实例，其中 HTTP/1.1 的实例就是 `HFXProxy.PRun`（`HFXBackH1.into_b`、`out_of_b`）。执行不预设响应选得对，也不预设两侧耦合：任一侧的流重置、GOAWAY 或断开都不要求另一侧变化（`HFXBack.down_alone`、`up_goes`）。每条上游请求恰有一条来源记录（`HFXBack.sends_asked`、`one_source`）。上游换成 HTTP/2 或 HTTP/3 后，正确与错配的两条执行在两侧连接上仍可完全相同（`HFXBackEx.h2_whole`、`h3_whole`、`h3_wrong`）。HF-X 与 SD 共用的接收方事件 `CEnd`（得知流结束）与 `CDone`（宣告消息完整）对 `XRun` 双向保守（`HFXH3End.crun_x`、`xrun_c`），提前宣告的执行没有被排除（`HFXBackH3Done.too_soon`）。代理取用的每条 HTTP/3 响应都对应 SD-TR 的一个响应区间，起点相同（`HXBackSpan.shown_span`、`shown_claim`）。见 [`hf-x-ix-v1.md`](hf-x-ix-v1.md)。

<!-- entry results-proved 1700 -->
- HF-X-IX：任意下游与上游的合并执行，其两侧投影、擦除与提升；来源记录与上游请求逐项同序、一个位置一个来源、所指的事情在它之前发生、执行继续时只增加；HTTP/1.1 上游与 `HFXProxy.PRun` 双向对应（`HFXBackH1.into_b`、`out_of_b`）；代理在 HTTP/2 上看到的响应是对端同一条流、同一序号的消息的开头（`HFXBackH2.shown2_said`），HTTP/3 上在 `Consistent3` 之下同样成立（`HFXBackH3.shown3_said`）。接收方结束事件对 `XRun` 双向保守（`HFXH3End.crun_x`、`xrun_c`）。全部不含公理。

<!-- entry theorems-lines 3900 -->

## 对称的上游执行语义与接收方结束事件 HF-X-IX（HFX81–HFX92）

见 [`hf-x-ix-v1.md`](hf-x-ix-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXBack.down_part`、`HFXBack.up_part`、`HFXBack.erase_b`、`HFXBack.lift_b` | 每条连接上的部分是该连接的执行；去掉代理动作得到连接的交错执行，反过来都能补上历史 | 无 |
| `HFXBack.sends_asked`、`HFXBack.gives_put` | 来源记录与上游开始的请求、下游生成的响应逐项同序相同 | 无 |
| `HFXBack.send_once`、`HFXBack.one_source`、`HFXBack.made_of_one` | 上游一个位置只有一条记录、一个来源 | `Once`；三个实例由 `HFXBackH1.h1_once`、`HFXBackH2.h2_once`、`HFXBackH3.h3_once` 给出 |
| `HFXBack.hold_before`、`HFXBack.pick_before`、`HFXBack.send_before`、`HFXBack.give_before`、`HFXBack.records_stay` | 记录所指的事情在它之前发生；执行继续时记录只增加 | 无 |
| `HFXBack.down_alone`、`HFXBack.up_alone`、`HFXBack.up_goes` | 任一侧可以单独继续，另一侧不变 | 无 |
| `HFXBackH1.into_b`、`HFXBackH1.out_of_b`、`HFXBackH1.there_and_back`、`HFXBackH1.back_and_there` | HTTP/1.1 上游的合并执行与 `HFXProxy.PRun` 一一对应 | 无 |
| `HFXBackH2.shown2_said`、`HFXBackH2.shown2_asked` | 看到的响应是对端在同一条流上所说消息的开头，标为完整时就是整条；那条流上开始过请求 | 无；`WRun` 要求读方与说方对同一帧理解相同 |
| `HFXBackH3.shown3_said` | 看到的响应从对端所写响应的同一位置开始，内容是它的开头 | 响应方向 `Consistent3`，对端写出的单元非空 |
| `HFXBackEx.h2_whole`、`HFXBackEx.h3_whole`、`HFXBackEx.h3_wrong`、`HFXBackEx.any_wires` | 正确与错配的执行在两侧连接上的事件相同 | 实例 |
| `HFXBackEx.h2_reset`、`HFXBackEx.reset_never`、`HFXBackEx.client_gone` | 上游或下游的流单独被重置，另一侧照常继续 | 实例 |
| `HFXH3End.crun_x`、`HFXH3End.xrun_c`、`HFXH3End.end_anywhere`、`HFXH3End.done_anywhere` | 加入得知结束与宣告完整两个事件，对 `XRun` 双向保守；条件成立时可在任何时刻插入 | 无 |
| `HFXH3End.end_grounds` | 得知结束之后，对端已结束且全部字节已读完，一直成立 | 无 |
| `HFXBackH3Done.whole_declared`、`HFXBackH3Done.prompted_shown` | 完整的最终响应都经代理宣告；先得知结束再宣告时，看到的响应与按传输事实判断的一致 | 后者需要 `Prompted` |
| `HFXBackH3Done.too_soon`、`HFXBackH3Done.cut_short` | 服务器尚未结束流，代理就把响应当作完整的取用；之后服务器可以再写出正文 | 实例，代理不满足 `Prompted` |
| `HFXBackH3Done.all_shown`、`HFXBackH3Done.all_most`、`HFXBackH3Done.some_left` | 看到的内容覆盖全部已解码位置是更强的性质；只采用一部分时，看到的是覆盖全部时的开头；两者有区别 | `all_most` 需要同一字段段没有两种解码结果；`some_left` 为实例 |
| `HFXBackH3Done.all_faithful` | 采用的值有依据、位置全部覆盖时，每个实际解码结果都被如实反映 | 同一位置没有互相矛盾的解码结果 |
| `HXBackSpan.shown_span`、`HXBackSpan.shown_claim`、`HXBackSpan.declared_claim` | 代理取用的 HTTP/3 响应对应 SD-TR 中起点相同的响应区间与声明，宣告完整的对应完整声明 | 无 |
| `HXBackSpan.span_shown`、`HXBackSpan.content_first` | 反过来，SD-TR 的区间要么是一条响应，要么由正文帧开始；后一种情形可以发生 | 后者为实例 |
| `HFXBackEx.unasked`、`HFXBackEx.misplaced` | HTTP/3 服务器可以在没有请求的流上写响应；读方切帧错误时响应的位置可以不对 | 实例，说明上面两条的条件 |

<!-- entry limitations-scope 3798 -->

- **对称的上游执行（HF-X-IX）**：`HFXBack.BRun` 只记录来源，不保证响应归属正确，也不规定两侧怎样联动。一条执行里的上游都是同一种协议；服务器推送、协议切换之后的字节、边收边发的单条响应不在内。`HFXBackH3.h3_back` 按传输事实判断 HTTP/3 响应是否完整，不表示代理已得知；`HFXBackH3Done.h3_done_back` 以代理自己的宣告为准，宣告是否有充分依据不由执行层判定。结束事件只加在 HTTP/3 上。`HFXH3Free.XRun` 允许服务器在没有请求的流上写响应（`HFXBackEx.unasked`），需要排除时应作为服务器的义务另加。

<!-- entry roadmap-done 2300 -->
| 对称的上游执行语义与接收方结束事件 HF-X-IX（HFX81–HFX92），评审通过，HF-X 恢复冻结 | 上游接口与合并执行；HTTP/1.1、HTTP/2、HTTP/3 三种上游；来源记录的唯一性与两侧独立；错配与流重置见证；HF-X 与 SD 共用的接收方结束事件（SD2-F32）；与 SD-TR 响应区间的对应 | [`hf-x-ix-v1.md`](hf-x-ix-v1.md) |

<!-- entry architecture-relations 7360 -->
| HF-X 各协议的执行 → 任意上游的代理联合历史 → SD-TR | 已证：上游接口 `HFXBack.back` 的三个实例；HTTP/1.1 上游与 `HFXProxy.PRun` 双向对应；每条上游请求恰有一条来源记录；执行层不依赖安全定义与 REF | `theories/HFXBack.v`、`theories/HFXBackH1.v`、`theories/HFXBackH2.v`、`theories/HFXBackH3.v`、`theories/HFXBackEx.v`、`theories/HFXH3End.v`、`theories/HFXBackH3Done.v`、`theories/HXBackSpan.v` | 响应归属正确与两侧联动不在定义中；HTTP/3 看到的内容忠实需要 `Consistent3` |

<!-- entry guide-paths 8620 -->
- 想描述上游是 HTTP/2 或 HTTP/3 的代理：读 [`hf-x-ix-v1.md`](hf-x-ix-v1.md)（HF-X-IX）。先读第一节的接口表与第八节的边界，再读 `theories/HFXBack.v` 的 `back`、`BStep` 与 `one_source`；具体执行从 `theories/HFXBackEx.v` 的 `story2` 与 `h2_whole` 读起。

<!-- entry results-main 1505 -->
- **HF-X 补充：响应增量生成语义（G9，HFX120–HFX128、HFX132–HFX134），已评审。** 应 IV-O437 的要求，服务器可以先确定响应的头部与定界方式，再逐次增加当时才确定的正文，最后结束或中止（`HXGrow.IRun`）。属于差分执行语义，标准语义没有改动。原有执行都可嵌入（`HXGrow.grow_embed`）；没有未完成的响应时，对应到规则与终态都相同的原执行（`HXGrow.grow_whole`）。同一条写到一半的执行可以继续到任何能完成它的正文（`HXGrowFact.two_futures`），标准规则下包括任何等长的正文（`HXGrowStd.any_length`）；一次给出全文的执行做不到（`HXGrowFact.whole_fixed`）。完整结束、中止与连接提前关闭是三个不同的事实。标准执行域 `HXGrowFrame.SRun` 要求定界标签与方法、状态码和响应字段一致，标签因此就是八位组实际结束的方式（`HXGrowFrame.finish_octets`）。见 [`hf-x-g9.md`](hf-x-g9.md)。

<!-- entry results-proved 1705 -->
- HF-X 补充 G9：响应逐步生成的执行，原有执行可嵌入；写出的内容总是已生成内容的前缀（`HXGrow.written_generated`）；每个响应编号唯一，至多结束一次（`HXGrowFact.start_once`、`HXGrowFact.end_once`）；有确定长度的响应开始写出后，结束位置已确定（`HXGrowFact.frame_finish`）；没有未完成的响应时，标准规则下最终性与 `vdone` 一致（`HXGrowFact.grown_vdone`）；标准响应规则下，每个非分块响应都有唯一一致的定界标签（`HXGrowFrame.right_label`、`HXGrowFrame.agree_one`）。全部不含公理。

<!-- entry theorems-lines 3905 -->

## HF-X 补充：响应增量生成语义（G9，HFX120–HFX128、HFX132–HFX134）

见 [`hf-x-g9.md`](hf-x-g9.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXGrow.grow_embed`、`HXGrow.grow_hf`、`HXGrow.answer_in_steps` | 原有执行可嵌入；一次给出的响应等于开始、任意切分地增加、结束 | 最后一条要求响应文本是头部加正文 |
| `HXGrow.grow_whole`、`HXGrow.grow_hf_back` | 对应到规则与终态相同的原执行，标准规则下是 `HFXRun.XRun` | 没有未完成或已中止的响应 |
| `HXGrow.grow_back` | 对每一个能完成它的正文，都有一条对应的原执行 | 无 |
| `HXGrow.grow_written`、`HXGrow.written_generated` | 写出的内容是已生成内容的前缀 | 无 |
| `HXGrowStd.any_length`、`HXGrowStd.any_close` | 一种正文能完成响应，则任何等长的正文（以关闭结束时任何正文）也能 | 响应写出规则取标准值，没有 `Transfer-Encoding`；后者还要求没有 `Content-Length` |
| `HXGrowFact.open_from`、`HXGrowFact.finish_from`、`HXGrowFact.goes_on` | 只追加，已生成的部分不变 | 无 |
| `HXGrowFact.start_once`、`HXGrowFact.end_once`、`HXGrowFact.not_both`、`HXGrowFact.fate` | 响应编号唯一；仍在生成、已中止、已结束三者之一 | 无 |
| `HXGrowFact.all_futures`、`HXGrowFact.two_futures` | 同一条执行可以继续到每一种能完成响应的正文，并全部写出 | 响应仍在生成 |
| `HXGrowFact.whole_fixed` | 一次给出全文的执行中，下一个八位组在一切后续中相同 | 有内容待写 |
| `HXGrowFact.stopped_stays`、`HXGrowFact.never_whole`、`HXGrowFact.cut_stays` | 中止后不再生成；定长响应中止后永远写不满；提前关闭后不再生成也不再写出 | 无 |
| `HXGrowFact.frame_kept`、`HXGrowFact.frame_finish`、`HXGrowFact.frame_sender` | 发送方在正文生成之前就确定结束位置，与 `HXPledge.Sender_pledge` 对应 | 无正文或定长，已写出至少一个八位组 |
| `HXGrowFact.ipledged_kept`、`HXGrowFact.ipledged_one`、`HXGrowFact.iserver_settled`、`HXGrowFact.iclient_settled` | 读取方的承诺保留、唯一；读取规则已确定长度时只能在该处结束 | 后两条要求规则在当前状态确定长度 |
| `HXGrowFact.open_not_final`、`HXGrowFact.final_whole`、`HXGrowFact.grown_vdone` | 未完成的响应没有给出最终响应；其余情形与 `HXFinal.Server_final`、`vdone` 一致 | 后两条要求没有未完成或已中止的响应；最后一条要求标准规则 |
| `HXGrowEx.open_to_all`、`HXGrowEx.or_given_up`、`HXGrowEx.not_at_once` | 同一条写到一半的执行，可以以任何两个字节结束，也可以中止；一次给出全文的执行不能 | 全部标准规则的实例 |
| `HXGrowEx.close_alike` | 以关闭结束的响应，结束与中止在连接上相同 | 任意规则 |
| `HXGrowFrame.agree_one`、`HXGrowFrame.length_not_close`、`HXGrowFrame.length_agrees` | 与响应字段一致的定界标签至多一个；有 `Content-Length` 时不是以关闭结束 | 后两条要求没有 `Transfer-Encoding`；最后一条还要求该方法与状态码下有正文 |
| `HXGrowFrame.right_label`、`HXGrowFrame.right_steps` | 标准规则允许的响应都有一致的标签；一次给出的响应可以用它逐步生成 | 响应规则取标准值；响应不是分块编码 |
| `HXGrowFrame.right_octets`、`HXGrowFrame.finish_octets`、`HXGrowFrame.no_false_close` | 标签一致时，它就是八位组实际结束的方式 | 前两条要求响应规则取标准值；后两条要求执行属于 `SRun` |
| `HXGrowFrame.seen_length`、`HXGrowFrame.seen_close`、`HXGrowFrame.finish_unseen` | 已生成、已写出、对端已看到结束三者的关系 | 无 |
| `HXGrowFrameEx.closing_run`、`HXGrowFrameEx.closing_only`、`HXGrowFrameEx.mislabelled` | 定长响应发送后关闭，标签仍是定长；误标的执行不属于 `SRun` | 全部标准规则的实例 |

<!-- entry limitations-scope 3799 -->

- **响应增量生成语义（HF-X 补充 G9）**：只涉及 HTTP/1.1 一条连接的响应方向，一次生成一个响应，不含 chunked、HTTP/2、HTTP/3 与代理的联合执行。中止后不能在同一连接上开始下一个响应（G2 的这一部分没有做），也没有与错序写出（G4）合并。读取方的承诺 `HXGrowFact.IReader_pledge` 以增量执行的后续定义，没有证明它与 `HXPledge.Reader_pledge` 相同。`HXGrow.grow_back` 选出的原执行只用于证明，不表示服务器事先知道全文。`HXGrow.IRun` 不检查定界标签是否正确，讨论标准行为要用 `HXGrowFrame.SRun`；分块编码的响应没有一致的标签。

<!-- entry roadmap-done 2305 -->
| HF-X 补充：响应增量生成语义（G9，IV-O437，HFX120–HFX128、HFX132–HFX134），已评审 | 先定头部与定界，再逐次增加正文；原执行可嵌入；同一前缀承接不同正文；结束、中止、提前关闭分开；边界承诺与最终性 | [`hf-x-g9.md`](hf-x-g9.md) |

<!-- entry architecture-relations 7365 -->
| 一次给出全文的执行 → 响应增量生成的执行 → IV-XII | 已证：原执行可嵌入；没有未完成的响应时对应到规则与终态相同的原执行；其他情形对每一种完成方式各有一条 | `theories/HXGrow.v`、`theories/HXGrowStd.v`、`theories/HXGrowFact.v`、`theories/HXGrowEx.v`、`theories/HXGrowFrame.v`、`theories/HXGrowFrameEx.v` | 正文与上游到达内容的关系由 IV-XII-E 建立 |

<!-- entry guide-paths 8625 -->
- 想描述头部已写出、正文还在到达的响应：读 [`hf-x-g9.md`](hf-x-g9.md)。先读第二节的四个事件，再读 `theories/HXGrow.v` 的 `IStep`、`grow_back` 与 `grow_on`；实例从 `theories/HXGrowEx.v` 的 `open_to_all` 读起。

<!-- entry results-main 1502 -->
- **HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6，HFX99–HFX108、HFX118–HFX119），已评审。** 属于差分执行语义，标准语义没有改动。服务器怎样写响应、客户端把哪个响应当作最终响应，都成为可替换的规则（`HXReply.GRun`），取标准值时与原来的执行双向相同（`HXReply.reply_std`、`HXReply.reply_hf`）。发送方与读取方的边界承诺分别是执行中的事实（`HXPledge.Sender_pledge`、`HXPledge.Reader_pledge`），互不比较；读取方的承诺要求已读到头部、此后只能在一处结束、并且确能到达，单纯等待不算。有执行说明两方的承诺可以不同，而此时还没有取走任何消息（`HXPledgeEx.two_pledges`、`HXPledgeEx.two_pledges_back`）。服务器给出最终响应（`HXFinal.Server_final`，包括在读完正文之前）与结算请求（`HXReply.Server_done`）是两个事实；标准规则下前者与原有的 `vdone` 一致（`HXFinal.final_vdone`）。见 [`hf-x-g356.md`](hf-x-g356.md)。

<!-- entry results-proved 1702 -->
- HF-X 补充 G3、G5、G6：响应写出规则与最终性规则可替换的执行，取标准值时与 `HXWrite.WRun`、`HFXRun.XRun` 双向相同；规则允许的响应都可以给出，并可只写出任意前缀（`HXReply.reply_any`）；任意规则下每个请求在客户端至多结束一次、在服务器至多结算一次，并按次序（`HXReply.finals_in_turn`、`HXReply.dones_in_turn`）；一条消息的边界承诺唯一，形成后保留（`HXPledge.pledged_one`、`HXPledge.pledged_kept`）。全部不含公理。

<!-- entry theorems-lines 3902 -->

## HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6，HFX99–HFX108、HFX118–HFX119）

见 [`hf-x-g356.md`](hf-x-g356.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXReply.gstep_std`、`HXReply.reply_std`、`HXReply.reply_hf` | 响应写出与最终性规则取标准值时与 `HXWrite.WRun` 相同；五条规则都取标准值时与 `HFXRun.XRun` 相同 | 无 |
| `HXReply.reply_more`、`HXReply.reply_gany` | 规则放宽，执行只增不减 | 无 |
| `HXReply.reply_any` | 规则允许的任何响应都可以给出，并可只写出任意前缀 | 轮到服务器回答，且没有未写完的内容 |
| `HXReply.reply_octets`、`HXReply.reply_lies`、`HXReply.reply_one`、`HXReply.reply_before`、`HXReply.reply_overs`、`HXReply.reply_nums`、`HXReply.reply_keys` | 任意规则下仍成立的八位组、消息布局、处理次序与编号 | 无 |
| `HXReply.finals_in_turn`、`HXReply.dones_in_turn` | 每个请求在客户端至多结束一次，在服务器至多结算一次，并按请求次序 | 无 |
| `HXReply.final_by_status` | 标准规则下，客户端的判断由状态码与升级请求决定 | 最终性规则取标准值 |
| `HXPledge.hrun_strip`、`HXPledge.strip_lift`、`HXPledge.head_any`、`HXPledge.hrun_hf`、`HXPledge.hf_hrun` | 加入“客户端读到响应头部”的事件与服务器对提前响应的认定，对原执行双向保守 | 反方向要求规则对每个响应至少允许一种认定 |
| `HXPledge.exec_hf`、`HXPledge.head_matters` | 规则、配置与事件一起保存的执行；头部规则影响读取方的承诺 | 无 |
| `HXFinal.final_given`、`HXFinal.final_kept`、`HXFinal.final_or_done` | 服务器认定为最终的响应确已给出，认定保留 | 无 |
| `HXFinal.final_pre`、`HXFinal.final_vdone`、`HXFinal.settled_final` | 服务器的最终响应与原有 `pre_final`、`vdone` 一致；已结算的必有最终响应 | 提前响应的认定取标准值；后两条还要求响应写出取标准值 |
| `HXFinalEx.early_agreed` | 提前给出最终响应时，双方认定一致，而服务器尚未结算 | 全部标准规则的实例 |
| `HXFinalEx.each_says`、`HXFinalEx.client_alone`、`HXFinalEx.server_alone` | 同一响应、相同边界，双方对最终性的认定可以不同 | 放宽的规则，响应非空 |
| `HXPledge.sender_kept`、`HXPledge.sender_one`、`HXPledge.sender_alone` | 发送方的承诺保留、唯一，其他消息不占用这段位置 | 无 |
| `HXPledge.pledged_kept`、`HXPledge.pledged_one`、`HXPledge.pledged_binds` | 读取方的承诺形成后保留、唯一，并约束以后的取走 | 无 |
| `HXPledge.server_settled`、`HXPledge.client_settled` | 读取规则已确定长度时，以后只能在该处结束 | 规则在当前状态确定长度 |
| `HXPledgeEx.two_pledges`、`HXPledgeEx.two_pledges_back` | 两方承诺的边界可以不同 | 实例，请求不声明关闭并满足持久连接的要求 |

<!-- entry limitations-scope 3799 -->

- **响应写出、边界承诺与最终性（HF-X 补充 G3、G5、G6）**：只涉及一条 HTTP/1.1 连接，没有写出代理的联合执行。服务器仍按请求次序回答。`HXPledge.Reader_pledge` 依赖读取规则和模型允许的后续行为，只看事件列表得不到；引用或导出一条差分执行时须给出完整的 `HXPledge.exec`（五条规则、头部规则、双方配置与事件）；它不判断是否失步。`XRun` 上的已有定理不自动适用于 `HXReply.GRun`。

<!-- entry roadmap-done 2302 -->
| HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6，HFX99–HFX108、HFX118–HFX119），已评审 | 响应写出与最终性规则可替换，标准值双向退回；发送方与读取方的边界承诺；客户端读到响应头部的事件；最小见证 | [`hf-x-g356.md`](hf-x-g356.md) |

<!-- entry architecture-relations 7362 -->
| 请求写出规则可替换的执行 → 五条规则可替换的执行 → 边界承诺与最终性 | 已证：标准值双向退回 `HXWrite.WRun` 与 `HFXRun.XRun`；承诺唯一并保留 | `theories/HXReply.v`、`theories/HXPledge.v`、`theories/HXPledgeEx.v`、`theories/HXFinal.v`、`theories/HXFinalEx.v` | 与 SD 边界条件的连接由 SD-TR 承担 |

<!-- entry guide-paths 8622 -->
- 想说明一方已确定消息在哪里结束，或描述写出不合规响应的服务器：读 [`hf-x-g356.md`](hf-x-g356.md)。先读第一节的规则表与第四节的两种承诺，再读 `theories/HXPledge.v` 的 `Reader_pledge` 与 `server_settled`；最小见证从 `theories/HXPledgeEx.v` 的 `two_pledges` 读起。想比较双方对最终响应的认定：读 `theories/HXFinal.v` 的 `Server_final` 与 `theories/HXFinalEx.v`，不要用表示结算的 `Server_done`。

<!-- entry results-main 1501 -->
- **HF-X 补充：可替换的请求写出规则（G1，HFX93–HFX98），已评审。** 应历史失步机制复审登记的缺口，请求的写出方可以写任意八位组。它属于差分执行语义，标准语义仍要求请求合规，没有改动。做法是把 HF-X 对请求八位组的一条要求变成参数，与 QA 的两条读取规则并列（`HXWrite.WRun`），状态、事件与其余条件不变。取合规规则时与原来的执行双向相同（`HXWrite.write_std`、`HXWrite.write_hf`）；任意规则下的执行属于原来的执行，当且仅当其中每个请求都写得合规（`HXWrite.write_back`）。任意规则下，两端对请求的结束位置理解不同时，SD 的核心条件不成立（`HXWriteEx.take_apart`）；客户端当作一个请求写出的内容可以被标准的服务器读成两个（`HXWriteEx.one_for_two`）。见 [`hf-x-g1.md`](hf-x-g1.md)。

<!-- entry results-proved 1701 -->
- HF-X 补充 G1：请求写出规则可替换的执行，取合规规则时与 `QARecv.RRun`、`HFXRun.XRun`、`HFXProxy.PRun` 双向相同（`HXWrite.write_std`、`HXWrite.write_hf`、`HXWrite.written_hf`）；规则允许的任意多个请求都可以依次写出（`HXWrite.writes`）；任意规则下，各消息仍首尾相接，每一端仍依次处理已到达的内容（`HXWrite.write_lies`、`HXWrite.write_overs`）。全部不含公理。

<!-- entry theorems-lines 3901 -->

## HF-X 补充：可替换的请求写出规则（G1，HFX93–HFX98）

见 [`hf-x-g1.md`](hf-x-g1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXWrite.write_std`、`HXWrite.write_hf` | 取合规规则时与 `QARecv.RRun` 相同；三条规则都取标准值时与 `HFXRun.XRun` 相同 | 无 |
| `HXWrite.write_back`、`HXWrite.write_back_hf` | 一条执行属于原来的执行，当且仅当其中开始的每个请求都写得合规 | 无 |
| `HXWrite.write_more`、`HXWrite.write_any` | 规则放宽，执行只增不减 | 无 |
| `HXWrite.begun_ruled`、`HXWrite.writes`、`HXWrite.write_arrives`、`HXWrite.writes_one` | 开始的请求都满足规则；规则允许的都写得出，任意开头都可以已到达 | 后三条要求请求不声明关闭，并满足持久连接的要求 |
| `HXWrite.write_octets`、`HXWrite.write_lies`、`HXWrite.write_one`、`HXWrite.write_overs`、`HXWrite.write_nums` | 任意规则下仍成立的八位组、消息布局、处理次序与编号 | 无 |
| `HXWrite.written_std`、`HXWrite.written_hf`、`HXWrite.written_back`、`HXWrite.written_sent`、`HXWrite.written_send` | 任意前端的代理上，同样的对应、来源与可达性 | 无；`written_send` 要求上游连接空闲 |
| `HXWriteEx.take_apart` | 服务器读到的结束位置与写出方不同，则 `TRCommon.Core` 不成立 | 任意三条规则 |
| `HXWriteEx.beyond`、`HXWriteEx.any_take`、`HXWriteEx.one_for_two` | 不合规写法可达且原来写不出；两端的结束位置可以任意组合；一个请求被标准的服务器读成两个 | 请求不声明关闭，并满足持久连接的要求 |

<!-- entry limitations-scope 3799 -->

- **可替换的请求写出规则（HF-X 补充 G1）**：`HXWrite.WRun` 属于差分执行语义，其中的执行不表示 RFC 允许；它只放开 HTTP/1.1 请求方向的八位组。响应的写出见 [`hf-x-g356.md`](hf-x-g356.md)；放开回答次序的执行见 [`hf-x-g4.md`](hf-x-g4.md)；写到一半放弃、代理不知道的多余请求仍按 HF-X（缺口 G2、G7，没有做）。`XRun` 与 `QARead.Run` 上的已有定理不自动适用于 `WRun`。写出规则只看代理想发的请求，看不到下游的原始请求。

<!-- entry roadmap-done 2301 -->
| HF-X 补充：可替换的请求写出规则（G1，HFX93–HFX98），已评审 | 写出方可写任意八位组；合规执行作为特例双向对应；任意规则下的一般性质；代理联合执行；最小见证；G2 至 G7 的评估 | [`hf-x-g1.md`](hf-x-g1.md) |

<!-- entry architecture-relations 7361 -->
| HF-X 与 QA 的执行 → 请求写出规则可替换的执行 → SD-TR | 已证：取合规规则时与 `QARecv.RRun`、`HFXRun.XRun` 双向相同；两端结束位置不同则核心条件不成立 | `theories/HXWrite.v`、`theories/HXWriteEx.v` | 只涉及 HTTP/1.1 请求方向；已有执行上的定理不自动适用 |

<!-- entry guide-paths 8621 -->
- 想描述写出不合规请求的客户端或代理：读 [`hf-x-g1.md`](hf-x-g1.md)。先读第一节的参数与第三节的对应，再读 `theories/HXWrite.v` 的 `WStep`、`write_back` 与 `writes`；最小见证从 `theories/HXWriteEx.v` 的 `one_for_two` 读起。

<!-- entry results-main 1506 -->
- **HF-X 补充：读取方承诺的对应（HF-F336、HF-F340，HFX130–HFX131），已评审。** 请求方向上，服务器正在读正文时，`HXPledge.Reader_pledge` 与 SD-TR 的 `TRPledge.Held_here` 等价（`HXPledgeTR.pledge_iff`），对一切客户端成立的 `HXPledgeTR.Firm_pledge` 与核心条件使用的 `TRPledge.Pledged` 等价（`HXPledgeTR.firm_iff`），前者不足以推出后者（`HXPledgeTR.not_firm`）；写出方的承诺与 SD-TR 登记的边界只差“至少写出一个八位组”，而读取方已形成承诺时这一点必然成立（`HXPledgeTR.sender_iff`、`HXPledgeTR.reader_sent`）。回答次序可替换的执行另有自己的承诺，与放宽规则下的承诺都成立时结束位置相同（`HXOrderPledge.order_agrees`），标准次序下等价（`HXOrderPledge.order_pledge_std`）。见 [`hf-x-f336.md`](hf-x-f336.md)。

<!-- entry theorems-lines 3906 -->

## HF-X 补充：读取方承诺的对应（HF-F336、HF-F340，HFX130–HFX131）

见 [`hf-x-f336.md`](hf-x-f336.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXPledgeTR.pledge_tr` | HF 的读取方承诺推出 SD-TR 的 `Held_here` | 请求方向；其余四条规则取标准值；服务器规则满足 `QABound.Solid` |
| `HXPledgeTR.tr_pledge`、`HXPledgeTR.pledge_iff`、`HXPledgeTR.pledge_hf` | 反方向与等价 | 同上，且服务器正在读请求正文 |
| `HXPledgeTR.firm_iff`、`HXPledgeTR.firm_tr` | 对一切客户端成立的承诺与 SD-TR 核心条件使用的 `TRPledge.Pledged` 等价；一旦形成，就进入 SD-TR 的登记 | 第一条同上；第二条不要求正在读正文 |
| `HXPledgeTR.not_firm` | 只对这一个客户端成立的承诺，不足以推出 `TRPledge.Pledged` | 任意头部规则下的一条具体执行 |
| `HXPledgeTR.sender_iff`、`HXPledgeTR.reader_sent` | 写出方的承诺等于 SD-TR 登记的边界加上已写出至少一个八位组；读取方已形成承诺时后者成立 | 请求方向；其余四条规则取标准值；第二条还要求 `QABound.Solid` |
| `HXOrderPledge.opledged_kept`、`HXOrderPledge.opledged_one` | 次序可替换的执行中，承诺保留且唯一 | 无 |
| `HXOrderPledge.order_agrees`、`HXOrderPledge.order_from_plain` | 与放宽规则下的承诺结束位置相同；后者在消息仍能取走时推出前者 | 无 |
| `HXOrderPledge.order_pledge_std` | 与相同规则下的 `HXPledge.Reader_pledge` 等价 | 标准次序 |

<!-- entry limitations-scope 3794 -->

- **读取方承诺的对应（HF-F336、HF-F340）**：与 SD-TR 的等价只在请求方向、服务器正在读正文、其余四条规则取标准值时证明；“正在读正文”是否必要没有证明。没有证明次序可替换的执行中的承诺必定是放宽规则下的承诺。`HXOrderPledge.OReader_pledge` 与 `HXGrowFact.IReader_pledge` 只考虑当前执行的后续，没有像 `HXPledgeTR.Firm_pledge` 那样对一切客户端成立的保证，不能直接当作 SD 核心条件使用的承诺。

<!-- entry roadmap-done 2306 -->
| HF-X 补充：读取方承诺的对应（HF-F336、HF-F340，HFX130–HFX131），已评审 | 与 SD-TR 的两种承诺在请求方向分别等价；写出方的差别；次序可替换的执行中的承诺 | [`hf-x-f336.md`](hf-x-f336.md) |

<!-- entry results-main 1504 -->
- **HF-X 补充：响应为谁生成、按什么次序写出、归给谁（G4，HFX113–HFX117），已评审。** 属于差分执行语义，标准语义与先进先出定理没有改动。服务器生成响应与写出响应成为两个事件，回答次序是可替换的规则（`HXOrder.ORun`），取标准次序时与原来的执行双向相同（`HXOrder.order_std`、`HXOrder.std_order`）。来源（`HXOrder.Made`）、写出位置与客户端的归属（`HXOrder.Credited`）互不推导。读写与分帧都合规、只有次序不同时，有执行把一个请求的响应归给另一个请求；两条响应内容相同时，连接上的事件与正确配对的执行逐项相同（`HXOrderEx.no_look`）。见 [`hf-x-g4.md`](hf-x-g4.md)。

<!-- entry results-proved 1704 -->
- HF-X 补充 G4：回答次序可替换的执行，取标准次序时与 `HXPledge.HRun` 双向相同；写出的每个响应恰有一个来源，并在写出之前已为已取走的请求生成（`HXOrder.source_some`、`HXOrder.source_once`、`HXOrder.made_before`）；验收的四种对照执行都可达（`HXOrderEx.straight_run`、`HXOrderEx.ahead_run`、`HXOrderEx.crossed_run`、`HXOrderEx.alike_run`）。全部不含公理。

<!-- entry theorems-lines 3904 -->

## HF-X 补充：响应为谁生成、按什么次序写出、归给谁（G4，HFX113–HFX117）

见 [`hf-x-g4.md`](hf-x-g4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXOrder.order_std`、`HXOrder.std_order` | 取标准次序时与 `HXPledge.HRun` 双向相同 | 次序规则取 `in_order` |
| `HXOrder.plain_run`、`HXOrder.order_more` | 去掉来源后是放宽响应内容条件的 `HRun` 执行；规则放宽，执行只增不减 | 无 |
| `HXOrder.made_once`、`HXOrder.source_once`、`HXOrder.source_some`、`HXOrder.source_stays` | 写出的每个响应恰有一个来源，执行延长时不变 | 无 |
| `HXOrder.source_asked`、`HXOrder.idle_no_source` | 来源标记与日志项一致，包括协议切换；不涉及请求的日志项不作为来源 | 后一条排除提前响应 |
| `HXOrder.made_before`、`HXOrder.one_place` | 写出之前已为已取走的请求生成；一个八位组只属于一个响应 | 无 |
| `HXOrder.in_order_turn`、`HXOrder.once_each` | 标准次序下来源就是写出的次序；`each_once` 下每个请求至多回答一次 | 相应的次序规则 |
| `HXOrderEx.straight_story`、`HXOrderEx.ahead_story`、`HXOrderEx.crossed_story`、`HXOrderEx.crossed_half_story`、`HXOrderEx.alike_story`、`HXOrderEx.cuts_agree` | 对照执行中每条响应的来源与归属；两端的请求边界一致 | 实例 |
| `HXOrder.final_for_some`、`HXOrder.in_order_final` | 服务器给出的最终响应是为哪个请求；标准次序下与 `HXFinal.Server_final` 相同 | 后一条要求次序规则取 `in_order` |
| `HXOrder.as_exec_runs` | 完整保存的执行 `HXOrder.oexec` 去掉来源后是 `HXPledge.exec` 的执行 | 无 |
| `HXOrderEx.idle_switch_run`、`HXOrderEx.idle_switch_source` | 用协议切换回答空闲超时的执行，其响应没有请求来源 | 放宽的规则 |
| `HXOrderEx.crossed_final` | 客户端已结束第一个请求，而服务器只为第二个请求给出过最终响应 | 实例 |
| `HXOrderEx.no_look`、`HXOrderEx.only_free` | 连接上的事件不能确定来源；错序执行在标准次序下不可达 | 实例 |

<!-- entry limitations-scope 3794 -->

- **响应来源与回答次序（HF-X 补充 G4）**：只涉及一条 HTTP/1.1 连接，没有代理一侧；没有多余的响应。引用或导出时须给出完整的 `HXOrder.oexec`（五条规则、头部规则、次序规则、双方配置与事件）。`HXOrder.plain_run` 投影到放宽的规则，读取方的承诺不能由此直接搬用。`HXOrder` 只给出执行事实，不判断是否失步；“错序执行只违反 SD 核心的 `k_answer`”还没有证明，由 SD-TR 与 X-A 承担。

<!-- entry roadmap-done 2304 -->
| HF-X 补充：响应为谁生成、按什么次序写出、归给谁（G4，HFX113–HFX117），已评审 | 生成与写出分开；回答次序可替换，标准值双向退回；三个独立事实；四种对照执行。后续：SD-TR 改用来源事实，X-A 完成 PH-42 见证 | [`hf-x-g4.md`](hf-x-g4.md) |

<!-- entry architecture-relations 7364 -->
| 五条规则可替换的执行 → 回答次序可替换的执行 → 响应来源 | 已证：标准次序双向退回 `HXPledge.HRun`；来源唯一并保留 | `theories/HXOrder.v`、`theories/HXOrderEx.v` | SD 核心的 `Answers` 改取来源事实由 SD-TR 承担 |

<!-- entry guide-paths 8624 -->
- 想描述响应错序或归属错误：读 [`hf-x-g4.md`](hf-x-g4.md)。先读第二节的三个事实，再读 `theories/HXOrder.v` 的 `OStep` 与 `Made`；对照执行从 `theories/HXOrderEx.v` 的 `crossed_half` 读起。

<!-- entry results-main 1503 -->
- **HF-X 补充：QPACK 阻塞流上限与 SETTINGS 绑定（HS-F333，HFX109–HFX112），已评审。** 原来的 `HFXConform.H3Conforms` 只绑定了表容量，阻塞流上限可以任取，因此弱于 RFC 9204 §2.1.2。新增的 `HFXBudget.H3Budgeted` 要求编码所用的上限取自对端的 SETTINGS（没有写出则为 0），并要求读到对端 SETTINGS 之前只用静态表和字面量。它推出原条件，所以原有结论照样可用（`HFXBudget.budgeted_conforms`、`HFXBudget.budgeted_both`）；有执行满足原条件而不满足新条件（`HFXBudgetEx.old_condition_is_weaker`）。见 [`hf-x-f333.md`](hf-x-f333.md)。

<!-- entry results-proved 1703 -->
- HF-X 补充 HS-F333：两端满足 `HFXBudget.H3Budgeted` 时，每一端编码所用的容量与阻塞流上限正是对端宣告的数（`HFXBudget.limits_agree`），并且执行的每一时刻都不超过上限（`HFXBudget.writer_bounded`、`HFXBudget.reader_bounded`）。全部不含公理。

<!-- entry theorems-lines 3903 -->

## HF-X 补充：QPACK 阻塞流上限与 SETTINGS 绑定（HS-F333，HFX109–HFX112）

见 [`hf-x-f333.md`](hf-x-f333.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXBudget.budgeted_conforms` | 加强条件推出 `HFXConform.H3Conforms` | 无 |
| `HFXBudget.budgeted_both`、`HFXBudget.limits_agree` | 两个方向都解释一致；两端所用的容量与阻塞流上限相同 | 两端 `H3Budgeted` 与 `XRun` |
| `HFXBudget.omitted_is_zero` | SETTINGS 没有写标识 7 时，宣告的上限是 0 | 无 |
| `HFXBudget.writer_bounded`、`HFXBudget.reader_bounded` | 可能阻塞与实际阻塞的流数始终不超过上限 | 一端按规则编码或解码 |
| `HFXBudget.no_budget_no_block`、`HFXBudget.no_allowance_no_wait` | 上限为 0 时，字段段不引用动态表条目 | 还没有读到反馈，或还没有读到编码器指令 |
| `HFXBudgetEx.good_client_budgeted`、`HFXBudgetEx.good_server_budgeted` | 有使用动态表的执行满足加强条件 | 实例 |
| `HFXBudgetEx.old_condition_is_weaker` | 有执行满足 `H3Conforms`，而取任何数都不满足加强条件 | 实例 |
| `HFXBudgetEx.early_static_needed` | 两条事件相同、只有次序不同的执行：其余义务以同样的数都成立，只有 `EarlyStatic` 在一条中成立、在另一条中不成立（HFX129） | 实例 |

<!-- entry limitations-scope 3798 -->

- **HTTP/3 端点合规条件（HS-F333）**：`HFXConform.H3Conforms` 没有绑定 QPACK 阻塞流上限，以它为前提的结论仍成立，但“两端 `H3Conforms`”不等于完整的 RFC 合规。`HFXBudget.H3Budgeted` 补上了这一项和读到 SETTINGS 之前的限制；它只覆盖 QPACK 的两项 SETTINGS，不覆盖 0-RTT。

<!-- entry roadmap-done 2303 -->
| HF-X 补充：QPACK 阻塞流上限与 SETTINGS 绑定（HS-F333，HFX109–HFX112），已评审 | 加强的 HTTP/3 合规条件；推出原条件；两端上限相同；区分两者的执行 | [`hf-x-f333.md`](hf-x-f333.md) |

<!-- entry architecture-relations 7363 -->
| `HFXBudget.H3Budgeted` → `HFXConform.H3Conforms` → 双向解释一致 | 已证；反方向不成立，有执行为证 | `theories/HFXBudget.v`、`theories/HFXBudgetEx.v` | HS 改用加强条件由 HS 承担；不覆盖 0-RTT |

<!-- entry guide-paths 8623 -->
- 想表达 HTTP/3 的一端遵守 RFC 对 QPACK 的要求：用 `HFXBudget.H3Budgeted`，不要只用 `HFXConform.H3Conforms`。读 [`hf-x-f333.md`](hf-x-f333.md)，见证从 `theories/HFXBudgetEx.v` 的 `good_t` 读起。

<!-- entry results-main 1507 -->
- **HF-X 补充：HTTP/3 响应为哪个请求生成（G10，HFX135–HFX139），已评审。** 应 HS671 的要求。原来的 HTTP/3 执行只记录服务器在哪条流上写出了帧，没有记录响应为谁生成。现在生成是单独的事件，来源可以是任一请求，也可以没有（`HXMade3.MRun`），不要求正确。属于差分执行语义，标准语义没有改动：原有执行配上任意来源都在其中（`HXMade3.any_labels`），因此在这个执行域中，连接上的事件不能确定来源（`HXMade3.no_wire_source`）。有执行说明，某条流的请求什么都没读到时，写在该流上的响应可以是为另一请求生成的，也可以没有来源（`HXMade3Ex.ahead_all`）；读到过也不表示响应是为它生成的（`HXMade3Ex.both_all`）。补充（HFX140–HFX142，待评审）：可以指定响应在何处生成（`HXMade3Put.placed`）；同一连接上满足 `HXMade3.Grounded` 的执行存在，当且仅当每一帧写出之前已读到其响应所为的请求（`HXMade3Put.grounded_iff`）；即使要求 `Grounded`，连接上的事件仍不能确定来源（`HXMade3Put.grounded_no_wire_source`）。

<!-- entry results-proved 1707 -->
- HF-X 补充 G10：HTTP/3 执行加上响应的生成来源，对 `HFXH3End.CRun` 双向保守（`HXMade3.under_run`、`HXMade3.any_labels`）；写出的每一帧恰有一个来源，且在写出之前已确定（`HXMade3.every_source`、`HXMade3.one_source`、`HXMade3.made_before`）；读取与来源互不推导的执行可达（`HXMade3Ex.ahead_all`、`HXMade3Ex.both_all`）。全部不含公理。

<!-- entry theorems-lines 3907 -->
## HF-X 补充：HTTP/3 响应为哪个请求生成（G10，HFX135–HFX139）

见 [`hf-x-g10.md`](hf-x-g10.md)。

| 定理 | 内容 | 附加条件 |
| --- | --- | --- |
| `HXMade3.under_run`、`HXMade3.any_labels` | 去掉来源后是 `HFXH3End.CRun` 的执行；反过来，每条这样的执行可以配任意来源 | 来源是请求流的编号或无 |
| `HXMade3.resourced`、`HXMade3.wire_blind`、`HXMade3.no_wire_source` | 连接事件逐项相同时来源可以任意，不能由连接事件确定 | 后一条要求帧非空 |
| `HXMade3.every_source`、`HXMade3.one_source`、`HXMade3.source_stays`、`HXMade3.made_before` | 请求流上写出的每个消息帧恰有一个来源，保留，且写出前已确定 | 唯一性要求帧非空 |
| `HXMade3.own_heard` | 响应写在自己请求的流上，且生成时已读到该请求，则写出前已读到该流的请求；逆命题不成立 | `Own_stream`、`Grounded` |
| `HXMade3.unread_not_own` | 该流什么都没读到时，写在其上的响应不是为该流的请求生成的 | `Grounded` |
| `HXMade3Ex.ahead_all`、`HXMade3Ex.both_all` | 同一连接事件下三种来源都可达 | 实例 |
| `HXMade3Put.placed` | 响应可以在指定的位置生成 | 服务器那时仍在运行；每一帧属于已生成的响应 |
| `HXMade3Put.grounded_run`、`HXMade3Put.grounded_iff`、`HXMade3Put.grounded_lanes` | 满足 `Grounded` 的执行存在，当且仅当每一帧写出之前已读到其响应所为的请求 | 无 |
| `HXMade3Put.grounded_blind`、`HXMade3Put.grounded_no_wire_source` | 要求 `Grounded` 时，连接事件仍不能确定来源 | 帧非空 |

<!-- entry limitations-scope 3794 -->
- **HTTP/3 响应的生成来源（HF-X 补充 G10）**：只涉及一条连接上服务器在请求流写出的 HEADERS 与 DATA 帧，没有推送，也没有与代理响应的来源（`BGive`（`theories/HFXBack.v`））合并。来源是执行给出的事实，不能由流号或读取时序推出。来源只是登记，不表示响应的内容由该请求决定。没有创建流的事件，不区分流是否已创建。请求流已创建、尚无请求字节到达就作答，裁决为有条件允许的规范解释；`HXMade3Ex` 的执行是否合规仍为 OPEN，其中的响应使用了请求的字段区段，不能直接作为合规见证。`HXMade3Put` 的一般构造可用于两端遵守协议的连接，但没有证明所配的来源合乎规范，所以没有证明在 RFC 合规域中来源仍不可恢复。

<!-- entry roadmap-done 2307 -->
| HF-X 补充：HTTP/3 响应为哪个请求生成（G10，HS671，HFX135–HFX139），已评审 | 生成成为单独的事件，来源可以是任一请求或无；对原执行双向保守；读取、来源、流号三个事实分开 | [`hf-x-g10.md`](hf-x-g10.md) |

<!-- entry architecture-relations 7367 -->
| HTTP/3 连接执行 → 带生成来源的执行 | 已证：双向保守；连接事件不能确定来源 | `theories/HXMade3.v`、`theories/HXMade3Ex.v` | HS671 改用来源事实由 HS 承担 |

<!-- entry guide-paths 8627 -->
- 想说明 HTTP/3 响应是为哪个请求生成的：读 [`hf-x-g10.md`](hf-x-g10.md)。先读第三节的三个事实，再读 `theories/HXMade3.v` 的 `MRun` 与 `Source_of`；实例从 `theories/HXMade3Ex.v` 的 `ahead_all` 读起。
