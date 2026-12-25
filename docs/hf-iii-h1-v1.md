# HTTP 协议形式化 HF-III-H1：连接上一个请求的完整生命周期

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，是 HF-III-H 的第一个交付单元，接在 [`hf-iii-g-v1.md`](hf-iii-g-v1.md) 之后：多请求连接、Expect、提前响应与请求生命周期的整合，处理 HF-R3、HF-R4。对应 RFC 9110 §10.1.1（Expect）、§15.2（1xx），RFC 9112 §9.3（持久连接上读完请求）、§9.6（关闭）。

阶段目标（用户 12:06 定向终审）：让多请求持久连接上的每一次交换都具有 Expect、提前响应、请求消费与放弃的实际执行语义，并证明这些行为与后续连接复用条件一致。三个接口：提前响应之后请求内容被读完、被放弃或仍在传输；上一次交换的结束状态决定下一次交换的开始；为 HS、SD-II、IV 给出清楚的字节区间与生命周期。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLife HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2568 -->共 2568 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFSeq.v` | HF-R4 | 请求分两步读：先读头部（`R1_head`，进入 `Bodying q`），再读内容（`R1_rest`，此时才记录 `Took q`）；也可以在内容之前停止（`R1_drop`）。`Sequence` 增加 `Q_head` |
| `theories/HFServerConn.v` | HF-R4 | 第 12 个字段 `s_pre`：在读内容之前已决定的响应；新步骤 `W_early`；`W_answer`、`W_switch` 把 `s_pre` 并入该请求的响应组；`vgroups`、`vdone`：客户端能读到的组 |
| `theories/HFConn.v`、`theories/HFMulti.v` | HF-R4 | `conn_head`；联合不变量与字节区间不变量改为在 `vgroups` 上陈述；`Decided`、`Written`、`Begun` 改用 `vdone` |
| `theories/HFLife.v` | HF-R3、HF-R4 | `final_written_cases`、`final_written`、`final_written_closed`、`final_kept`、`final_kept_closed` |
| `theories/HFExpectConn.v` | HF-R4 | 连接运行上的 Expect 合规谓词 `EPath`；`can_answer`、`proxy_free`、`bodying_next`、`halted_fixed`、`early_close_halts` |
| `theories/HFExpectConnEx.v` | HF-R4 | 具体字节上的见证与反向回归（第 3 节） |

## 0. 结论

1. **请求的消费粒度。** 服务器可以先读一个请求的头部而不读内容（`R1_head`），状态为 `Bodying q`。之后有三种走向（`HFExpectConn.bodying_next`）：
   - 内容到达并被读完（`R1_rest`）：这时才记录 `Took q`，消费的是整个请求（`Req lenient_req (s_in s) q (s_in s') cl`）；
   - 停止读取（`R1_drop`，或 `W_shut`），进入 `Halted`，该请求不被记录；
   - 仍在传输：状态保持 `Bodying q`，`W_arrive` 只追加输入。

   用户在 F109 接受了这一粒度：不要求表达「读了一部分内容」的状态。`R1_head` 与 `R1_drop` 不消费字节。
2. **提前响应。** 在 `Bodying q` 中，服务器可以在读内容之前决定并写出响应（`W_early`）：
   - 1xx（不能发给 HTTP/1.0，不能带 close：RFC 9110 §15.2）；
   - 或最终响应（§10.1.1「可以只凭请求行和头部决定」），不能是 101 或对 CONNECT 的 2xx（这两种在请求之后切换，仍走 `W_switch`）。

   已决定的响应放在 `s_pre`。读完内容后，`W_answer` 把 `s_pre` 与后续响应合成这个请求的一个响应组；如果 `s_pre` 里已经有最终响应，`W_answer` 不能再加响应或字节（`pre_final ... -> ws = [] /\ w = []`），所以不会重复计入。关闭连接的提前最终响应让连接进入 `Halted`、`WLast`，该请求永远没有记录（`early_close_halts`、`halted_fixed`）。
3. **客户端读到的组。** 客户端可以在请求被记录之前读到它的响应，甚至读到一个永远不会被记录的请求的响应（关闭连接的提前最终响应，或之后 `R1_drop`）。所以连接层的字节区间与生命周期改为在 `vgroups s`（`s_said s` 之后接上 `s_pre s` 组成的组）与 `vdone s` 上陈述。不使用新步骤的运行中 `s_pre` 始终为空，`vgroups = s_said`、`vdone = s_done`（`vgroups_nopre`、`vdone_nopre`、`server_replies_nopre`），已有执行是新执行中不用新步骤的特例。
4. **Expect 的执行语义。** `HFExpectConn.EPath` 是 `SStep` 运行中满足 `ExpectStep` 的那些，不是另一套步骤关系。`ExpectStep` 是源服务器的义务：如果它曾经在头部「裸露」时（头部之后什么都没有收到，`HeadBare`）读到一个期待 100-continue 的 HTTP/1.1 请求（`Owed q true`），那么它读这个请求头部之后的内容、并记录这个请求之前，必须已经决定了 100 或一个最终响应（`HFExpect.Answered`，103 不算）。
   - 头部到达时已经带着部分内容的，可以不发 100（§10.1.1「MAY omit」），`ExpectStep` 不约束；
   - 请求没有内容（头部之后不再消费字节）的，不约束；
   - 代理可以不发 100 就转发（`proxy_free`）；
   - 停止（`R1_drop`、`W_shut`）任何时候都允许。

   这个义务不会让服务器卡住（`can_answer`）：在 `Bodying q` 中、写端空闲、前面的请求都已回答、还没有提前最终响应时，发一个 100 是合法的一步，运行仍然合规。反向回归 `waiting_breaks`：服务器等待内容到达再读、什么都没发，每一步都是连接的合法步骤（`SPath`），但运行不合规（`~ EPath`）。
5. **上一次交换的结束状态决定下一次的开始。** 从 `Bodying q` 出发，下一个请求只能在 `Reading` 中开始读。进入 `Reading` 的唯一途径是读完整个请求（`R1_rest`），而且请求允许连接继续（`MayGoOn`）；关闭的提前最终响应、停止读取、关闭的 `W_answer` 都进入 `Halted`，在 `Halted` 中不会再有任何记录（`bodying_next`、`halted_fixed`）。见证 `continue_reuse`、`early_reuse`：下一个请求从这一个请求结束的位置开始读。
6. **HF-R3（读完即关闭、读完即切换时的区间保持）。** `final_written`：读到一条自定界的最终响应之前，这一组已经全部写出，客户端从开头收到的是前面各组的文本、接这一组的完整文本、接剩下的字节。`final_written_closed` 把它推广到自定界后关闭连接的最终响应（是否继续连接不影响，起作用的是响应怎样定界）。`final_kept`、`final_kept_closed`：从那一刻起的任何运行中，两端的字节流仍以这两段开头。以关闭定界（`ByClose`）的最终响应保留 `HFMulti.final_interval` 的例外（`final_written_cases` 的右支）。

## 1. 盘点

| 已有定义 | 阶段 | 本阶段的用法 |
| --- | --- | --- |
| `HFExpect.XStep`、`Answered`、`HFRequestFields.Owed`、`HeadAct` | HF-III-E | 单次交换上的 Expect 义务；`ExpectStep` 直接用 `Answered` 与 `Owed` |
| `HFSeq.Reads1`、`Sequence`、`MayGoOn` | HF-III-C | 增加 `R1_head`、`R1_rest`、`R1_drop`、`Q_head`；复用条件 `MayGoOn` 不变 |
| `HFServerConn.SStep`、`Replied`、`Told`、`SaysAlways` | HF-III-C、HF-III-D | 增加 `W_early`；`W_answer`、`W_switch` 并入 `s_pre` |
| `HFMulti.Steady`、`Framings`、`MInv`、`Ahead`、`XInv` | HF-III-D | 原定义保留（用户 12:31：不为 HS273 弱化 `MInv`、`Ahead`）；在 `vgroups` 上重新证明 |
| `HFDuplex.Wrote`、`HFMulti.IText` | HF-III-A、HF-III-D | `s_pre` 中的临时响应文本；提前最终响应的组 |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 提前响应的每条都有严格文法下的文本（`W_early` 的 `RspOctets rstrict`），1xx 不发给 HTTP/1.0、不带 close；最终响应合成的组满足 `Replied`，与 `W_answer` 一样受 `Told`、`SaysAlways` 约束。
- 记录 `Took q` 时消费的是整个请求（`bodying_next`）；之后进入 `Reading` 只在 `MayGoOn` 时（RFC 9112 §9.3、§9.6）。
- 合规运行中，源服务器在头部裸露之后读内容之前，已经决定了 100 或最终响应（`EPath` 的定义，反面见 `waiting_breaks`）。
- 客户端读到的每一组都是服务器决定的组（`HFMulti.received_decided` 在 `vdone` 上）。

### 2.2 充分性：规约允许的行为是否都能产生？

- 不使用新步骤，原有的全部运行仍在（第 0 节第 3 条）；新步骤只增加行为，没有删去已有步骤。
- 新增的行为都可达（第 3 节）：先发 100 再读内容；先发最终响应再读完内容并复用连接；先发最终响应再放弃读取；关闭连接的提前最终响应。
- 义务不阻塞：任何还没回答的裸头部状态都能发出 100（`can_answer`）。
- 客户端可以不等 100 就发内容（§10.1.1「MAY proceed」）；连接层的客户端步骤没有加任何等待条件。代理不受源服务器的 100 义务约束（`proxy_free`、`waiting_proxy`）。

### 2.3 可组合性：结论能否在更大的执行中使用？

合规前提的继承（每次组合已有执行模型都检查上一层的合规前提）：

| 上一层的合规前提 | 本阶段 | 说明 |
| --- | --- | --- |
| HF-III-E 服务器：裸头部且 `Owed` 时，只在有 100 或最终响应后继续（`owed_answered`、`X_readon`） | 继承为 `ExpectStep` | 同一个 `Answered`、`Owed`。HF-III-E 的「继续」在连接上就是读内容并记录请求 |
| HF-III-E 服务器：最终响应只凭头部决定（`x_by`） | 不继承，有替代条件 | 角色差异：连接层不建模应用的决定函数；`W_early` 只在内容读入之前发生，最终响应自然只依赖已有的头部 |
| HF-III-E 客户端：等待（`WaitOk`、`held_until`） | 不继承，有替代条件 | 角色差异：RFC 允许客户端不等待，连接层的客户端步骤保持 RFC 的全部自由；客户端的等待义务仍由 HF-III-E 的单次交换表达 |
| HF-III-E 中介：转发而不发 100 | 继承为 `proxy_free` | 只约束源服务器 |
| HF-III-C/D 服务器：`W_answer` 的 `Told`、`SaysAlways`、长度或 close 结束连接 | 完整继承 | 关闭的 `W_early` 要求同样的 `Told`、`SaysAlways` |
| HF-III-D 联合执行：`Steady`、`Framings`、`MInv`、`Ahead` | 定义保留 | 在 `vgroups` 上重新证明 |
| HF-III-G：`SwitchOk`、切换在请求之后 | 完整继承 | `W_early` 不能是 101 或 CONNECT 2xx；`W_switch` 要求 `pre_final` 为假 |
| HS 的日志归属（`resp_read_entry`、`RequestAttrib`、`ExceptionAttrib`） | 只在 `NoPre s` 时继承 | 提前响应的组可能没有日志条目；`early_close` 是一个这样的运行 |

## 3. 模型内见证与回归

都在 `theories/HFExpectConnEx.v`，请求是 HF-III-E 的 `q_e`（「Expect: 100-continue」，两字节内容），源服务器 `oe`，从全新连接开始：

| 见证 | 运行 | 结论 |
| --- | --- | --- |
| `continue_then_body`、`continue_reuse` | 头部裸露，发 100，写出；内容到达并读完；200 与 100 合成一组写出；下一个 GET 从这里开始读 | `EPath`；组为 `[r100; ok3_r]` |
| `early_final_read`、`early_reuse` | 只凭头部发 200，写出；之后读完内容（RFC 9112 §9.3），下一个 GET 从这里开始读 | `EPath`；写出 200 时 `vdone = 1`、`s_done = 0` |
| `early_final_dropped` | 同样先发 200，之后停止读取（`R1_drop`） | `EPath`；请求得到回答但永远不被记录 |
| `early_close` | 只凭头部发关闭连接的 417 | `EPath`；`Halted`，此后不会有记录，`vdone = 1` |
| `waiting_breaks` | 服务器让内容到达再读，什么都没发 | 是 `SPath`，不是 `EPath`（反向回归） |
| `waiting_proxy` | 同一个运行，服务器是代理 | `EPath` |

## 4. 已知限制

- 连接层不表达时间，所以「等待」的意思是：头部裸露之后，内容到达并被读取之前，服务器没有发出 100 或最终响应。
- 不表达读了一部分内容的状态（用户在 F109 接受）。
- 内容到达后停止读取，再关闭连接，不发任何响应，`ExpectStep` 不禁止（§9.6 允许随时关闭）。
- 中介转发 100-continue 请求、以及中介自己发 100 的情形，没有和 HF-III-F 的代理联合执行组合（HF-R7）。

## 5. 对 HS、SD-II 与 IV 的作用（兼容清单）

| 线 | 文件 | 陈述的变化 |
| --- | --- | --- |
| HS | `HSAnswer` | `RespDecided`、`RespExact` 改为在 `vgroups` 上；`conn_said` 为 `exists h u, s_out ++ s_left = u ++ pre_text (s_pre s) /\ Replies ... u h`；`resp_group_span` 增加前提 `i < s_done s` |
| HS | `HSAttrib` | 新定义 `NoPre s := s_pre s = []`，是 `resp_read_entry`、`request_attrib_no_refusal`、`exception_attrib_head`、`exception_attrib_no_refusal`、`exception_strict_iff`、`request_strict_iff`、`request_iff_no_idle_read`、`request_attrib_no_idled`、`hs_attrib_weakest` 的前提；`hs_attrib_three` 为 `StrictAttrib /\ (NoPre -> ExceptionAttrib) /\ (NoPre -> NoRefusal -> RequestAttrib)` |
| HS | `HSGot` | `SimInv`、`SimExact`、`steady_said_sim` 在 `vgroups` 上；`sim_server_step` 增加 `JRun`、`MInv` 前提（新增情形的证明写在其中，HS 的结论条数不变）；`request_sim`、`request_sim_no_idled`、`request_sim_jrun` 及其 `_live`、`_open` 形式增加 `NoPre`；`steady_said_sim` 一族（含 `_live`、`_open`、`_head`）只把 `s_said` 换成 `vgroups`，不加前提；`SimExact` 的量化方式不变 |
| HS | `HSFree`（#692） | `exception_attrib_idle_unanswered` 增加 `NoPre`；`client_step_free` 按 HF-R4 的 `MInv` 重写，仍不用界 `s_done s <= length (c_sent k)` |
| HS | `HSRefuse`、`HSSpan`、`HSParse`、`HSRead` | `resp_group_span_head`、`resp_span_agree`、`resp_span_fixed`、`resp_span_kept_agree`、`hs_conn_span`、`resp_span_parsed`、`resp_five_stages`、`hs_span_read` 增加前提 `i < s_done s` |
| HF（HS 使用） | `HFMulti` | `conn_exchange`、`group_interval`、`interval_kept`、`written_out`、`begun_out` 增加前提 `i < s_done s`；`last_out` 增加 `s_pre s = []`；`decided_unwritten` 增加 `vopen s = []`；`final_case`、`final_interval`、`owner_interval` 在 `vgroups` 上，结论以 `c_owner k < vdone s` 开头；`MInv`、`Ahead` 的定义不变 |
| SD-II | `SOEvent` | `W_early` 标为 `EvQuiet`；`StepKind` 的 `SK_read` 第二支为 `s_mode s2 = Halted \/ exists q, s_mode s2 = Bodying q`；新引理 `entry_live`；内部不变量 `MInv` 的最后一项改为「空区间时读端处于 `Passing` 或 `Halted`」。`took_span`、`refused_span`、`idled_span`、`pass_span`、`minv_run` 的陈述不变 |
| SD-II | `SNConn` | `entry_from_reading` 的结论为 `m = Reading \/ exists q, m = Bodying q`。`docs/entry/sdii.md` 与 SD-II-N 报告中「记录只在 `Reading` 中产生」的说法需要由 SD-II 更新 |
| SD-II | `SOCtl` | 构造的 `W_answer` 多一个前提；`pipeline_attrib`、`ctl_idle` 使用 `NoPre` |
| IV | `implementations/lifecycle` | 只给 `mkSconn` 加第 12 个参数；全部定理陈述不变 |

SD-II 的事件对应（O-O1-6）由 SD-II 完成：提前响应在 `SOEvent.lab` 中是 `EvQuiet`，组的合并只在 `W_answer`、`W_switch` 发生，`vdone`、`vgroups` 给出客户端能读的组；可用的见证名见第 3 节。

## 6. 逐条追溯

| RFC | 要求 | 结论 |
| --- | --- | --- |
| RFC 9110 §10.1.1 | 源服务器收到完整头部、期待 100-continue 且有内容时，必须立即发最终响应或 100，不能等内容 | `ExpectStep`、`EPath`；`can_answer`；`waiting_breaks` |
| RFC 9110 §10.1.1 | 已经收到部分或全部内容时可以不发 100 | `ExpectStep` 的前提 `HeadBare` |
| RFC 9110 §10.1.1 | 代理可以转发而不发 100 | `proxy_free`、`waiting_proxy` |
| RFC 9110 §10.1.1 | 客户端可以不等 100 就发内容 | 连接层客户端步骤不加等待条件 |
| RFC 9110 §15.2 | 1xx 不发给 HTTP/1.0；1xx 之后还有最终响应 | `W_early` 的前提；`W_answer` 合成组 |
| RFC 9112 §9.3 | 持久连接上服务器读完整个请求才读下一个 | `bodying_next`；`early_final_read`、`early_reuse` |
| RFC 9112 §9.6 | 发出 close 之后不再读；可以随时关闭 | `W_early` 的关闭分支、`early_close_halts`、`halted_fixed`；`R1_drop` |

## 7. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | `HFSeq.Reads1` 增加 `R1_head`、`R1_rest`、`R1_drop`，`Sequence` 增加 `Q_head`，新模式 `Bodying q`；`HFServerConn.sconn` 增加第 12 个字段 `s_pre`，`SStep` 增加 `W_early`，`W_answer` 增加前提 `pre_final (s_pre s) = true -> ws = [] /\ w = []`，`W_switch` 增加前提 `pre_final (s_pre s) = false`，`si_said` 的条件改为 `s_write s = WOpen \/ s_pre s <> [] -> k = CKeep`；新增 `vgroups`、`vdone`、`vopen`、`wleft`；`HFMulti` 的 `Decided`、`Written`、`Begun`、`Out`、`XInv` 改为在 `vdone`、`vgroups` 上 |
| 适用范围 | 服务器行为只增加（第 2.2 节）；已有运行是不用新步骤的特例。连接层结论在提前响应出现时按 `vgroups` 陈述；依赖日志条目的结论需要 `i < s_done s` 或 `NoPre` |
| 依赖影响 | 见第 5 节；HS 需要重新判断 `NoPre` 前提下的归属定理；SD-II 需要按新的 `StepKind` 与 `entry_from_reading` 更新文档 |
| 见证变化 | 已有见证只做机械修改（`mkSconn` 第 12 个参数、`W_answer` 多一个前提、模式匹配多一支）；`HFMultiEx.idle_crosses`、`idle_shut` 的结论末尾加上 `s_pre s = []`。新增第 3 节各条 |
| 回归结果 | 本地：`scripts/check-hf.sh`（2568 条）、`scripts/check-hs.sh`（合入 #692 后 796 条，冻结文本不变）、`scripts/check-iv-life.sh`（合入最新 main 后 465 条）、`scripts/check-sd-ii-o.py`、`check-sd-ii-n.py`、`check-sd-ii-n2.py`、`check-sd-ii-n3.py`、`check-sd-ii-m.py`、`check-sd-ii.py` 通过；完整检查由 GitHub 运行 |
