# SD-II-O 报告：写方记录、完整良构与响应实例来源（第二轮，第一部分）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

第一轮验收时提出的核心问题是：服务器产生多个响应时，能否证明客户端交付的每一个响应确实来源于相应的那一次请求处理，而不只是存在一个内容相同、编号相同的响应。本部分回答这个问题在 HF 上已经可以证明的部分，并补上写方记录。源码是 `theories/SOWrite.v`（写方区间与完整良构）、`theories/SORead.v`（响应实例来源）、`theories/SOEarly.v`（提前响应事件的检查）与 `theories/SOHist.v`（产生者与归属编号的错配），登记是 `evidence/sd-ii-o/round2.json`。全部定理在全局上下文下闭合（Print Assumptions）。

## 0. 结论

1. **写方区间取自客户端的正式发送记录（SD352-E）。** 客户端的 `c_sent` 是已开始发送的请求，`c_out ++ c_left` 是它们的文本（`HFClientConn.client_texts`）。`WSpans n qs v w` 把文本 `v` 切成每个请求一个区间。每次客户端运行上这样的切分存在且唯一（`client_wspans`、`wspans_unique`），区间 $j$ 里的字节就是第 $j$ 个请求的字节（`wspans_octets`），区间从 0 起首尾相接、都非空（`wspans_contig`、`wspans_nonempty`）。第一轮在对照里手写的写方区间 `w2` 就是客户端记录给出的区间（`pipeline_wspans`）。
2. **已登记、已决定、已写出分开（SD352-F）。** 已登记的是请求 `c_sent`（区间个数等于请求个数），已决定的是区间覆盖的字节，到 `wend w = length (c_out ++ c_left)` 为止（`wend_text`、`decided_written`），已写出的是前缀 `c_out`。三者在 HF 的运行上确实不同：`registered_unwritten`（请求已登记、字节已决定、还没写出）；`written_undelivered`（`idle_crosses` 中整条请求已写出，服务器一个字节也没收到）。
3. **完整的 `WFrec` 是 HF 的定理（SD352-G）。** `wfrec_run`：任意整条连接运行上，客户端记录给出的写方区间与服务器运行给出的消息区间满足 `SNSource.WFrec` 的全部条款：两边都从 0 起首尾相接且非空，并且读方不读未写出的字节（`Within`）。SD-II-N 中它是前提，第一轮只证明了读方一半（`msgs_wf`）。`JR1e k l`：写方区间取自客户端记录的 `R1e`；第一轮的流水线与空闲 408 两条对照上成立（`pipeline_jr1e`、`idle_jr1e`）。
4. **每条响应记录的来源（SD353-A 至 C）。** 整条连接的运行按相邻两个状态打标签（`SORead.STRun`、`jlab`，与 `HFMulti.Steady` 等价：`strun_steady`、`steady_strun`）。记下一条响应的那一步，标签给出它所记在的请求（客户端的 `c_owner`）和它解析的字节（前后两个读位置 `cpos`）；`recs` 是按时间顺序的全部响应记录。`inst_source`：在客户端仍在读取的状态上，记在请求 $i$ 名下、且第 $i$ 组已经完整的每条响应，都解析自服务器第 $i$ 组文本内部的字节：前面是前 $i$ 组的文本 `v0`（`HFMulti.GTexts`），自身落在 `v0` 与 `v0 ++ w` 之间，`w` 是服务器为这一组写出的文本（`HFDuplex.Wrote`），并且在客户端收到的字节与服务器写出的字节中处在同一位置。`inst_entry`：这一组正是服务器为第 $i$ 条日志条目决定的组（`Replied`）。所以一个请求拿到的是为它产生的那个响应实例，而不只是一个与它相等的值：来源由字节和位置决定。
5. **响应实例的形式对照（回应第一轮验收对 `swap_r7p` 的限制）。** `swap_r7p` 交换的是读取区间本身的顺序。这里的抽象记录按时间顺序列出每条响应记录的请求与区间（`InstSrc`）。`owner_swap`：读取区间保持正常顺序 `(0,1)`、`(1,2)`，只把两条记录所记的请求交换，`InstSrc` 不成立，而两份记录的区间序列完全相同。`swap_values`：两个响应内容相同时，交换前后客户端记录的（请求，响应）对集合相同，所以只按值比较的判断（包括 `ExceptionAttrib`，见 `SOCtl.exception_values`）看不出这种交换。HF 的运行中这种交换不会出现（`inst_attrib`）。
6. **按来源的归属候选（SD357-D）。** `InstAttrib k s l`：完整组下的每条响应记录都解析自服务器为同编号日志条目写出的文本，并且这段文本的起点绑定为前 $i$ 组的文本之后（`GTexts`），在客户端收到的字节与服务器写出的字节 `s_out` 中处在同一位置（第 8a 节）。`inst_attrib`：在 HF 每条客户端仍在读取的整条连接运行上成立；`pipeline_inst`：流水线上成立。它与 `ExceptionAttrib` 的区别是：它指出条目与字节，所以既保证实例而不只是值，也能从条目读出来源种类。
8. **移植到 #690 之后的执行域（第 8b 节）。** 客户端可读的组改为 `HFServerConn.vgroups`（已回答的组，加上提前开始的那一组），完整组按 `vdone` 计数。`recs_ok`、`inst_source` 改在 `vgroups` 上陈述；`inst_early`：记在提前组名下的响应来源是客户端在该位置发送的请求与服务器提前写出的响应（`PreOk`），不要求日志条目；`InstAttribV` 把两种来源合为一个候选。`W_early` 在 `SOEvent.lab` 中有独立事件 `EvEarly`（O-O1-6 完成）。
7. **408 的来源种类取自条目（SD357-E）。** `src_kind`：在 `InstAttrib` 下，每条响应记录的来源条目可以确定，来源种类（请求级记录，或者连接自身的 Idled 条目）由条目给出，不由状态码给出。这把第一轮的 `kind_not_status` 从两条并列的运行提升为候选定义本身的性质。

## 1. 写方记录（SD352-E、F）

`WSpans` 的两个构造子：空请求列表对应空文本；请求 `q` 的文本 `u`（`ReqOctets strict u q c`）后接其余请求的文本，区间是 `(n, n + length u)`。唯一性（`wspans_unique`）来自请求文本的自定界：同一段字节上两个请求文本的切分只有一种（`req_octets_split`，由 `HFSeq.req_one_cut` 得到）。

| 层次 | 记录 | 在 HF 中 |
| --- | --- | --- |
| 已登记 | `c_sent` | `K_start` 加入请求 |
| 已决定 | `WSpans 0 (c_sent k) (c_out k ++ c_left k) w` | `K_start` 决定这条请求的全部字节（`c_left`） |
| 已写出 | `c_out` | `K_write` 把 `c_left` 的前缀移到 `c_out` |
| 已送达 | 服务器的 `s_all` | `HFConn.conn_ends`：`s_all` 是 `c_out` 的前缀 |

## 2. 完整良构（SD352-G）

`wfrec_run` 的 `Within` 一项由三段不等式连起来：消息区间不超过服务器已消费的位置（`SOEvent.spans_le`），已消费的不超过已收到的 `s_all`，已收到的不超过已写出的 `c_out`，后者不超过已决定的 `wend w`。客户端还没有登记任何请求时，服务器什么也收不到，消息为空（`SOEvent.msgs_none`）。

这只是记录的良构，不是边界安全：任意整条连接运行上 `JR1e` 是否成立（没有拒绝时）仍是 O-O1-1，由 HS 主导。

## 3. 响应实例来源（SD353）

### 3.1 标签与记录

`jlab b b'`：如果客户端的 `c_got` 在这一步多了一项 `(i, r)`，标签是 `JRec i (cpos k) (cpos k')`，否则是 `JNone`。`c_got` 只在 `K_interim` 与 `K_final` 中增长，增长的那一项记在当时的 `c_owner` 名下（`kstep_got`）；读位置只增不减（`kstep_cpos`）。所以 `recs` 中每一项是一条单独的响应（不是一组），带它自己的区间与所记的请求（SD353-B）。

### 3.2 不变式

`recs_ok` 沿整条连接运行归纳，每一步都在 `HFMulti` 已证明的不变式（`steady_xinv`、`steady_minv`）上取得当时的位置事实：

- 记下一条响应时，客户端已消费的是前 $i$ 组的文本加上本组已读的临时响应（`XInv`），所以这条响应从 `v0` 之后开始；
- 本组完整（`c_owner` 从 $i$ 变为 $i+1$）的那一步，客户端已消费的恰好是前 $i+1$ 组的文本（`owner_start`），此前记在 $i$ 名下的响应都不超过这个位置；
- 两条事实在后续步骤中保持：服务器与客户端的记录只增长，`GTexts` 的前缀不变，读位置只增长（`recok_step`）。

`inst_source` 再用 `GTexts` 的唯一性（`HFMulti.gtexts_unique`）把前 $i+1$ 组的文本拆成前 $i$ 组加第 $i$ 组。`inst_entry` 与 `HFMulti.group_interval` 对齐，得到第 $i$ 条日志条目。

### 3.3 与值匹配的区别（SD353-C）

| 性质 | 比较什么 | 能否看出内容相同的实例交换 |
| --- | --- | --- |
| `ExceptionAttrib`、`StrictAttrib` | 同编号下客户端记录的值与服务器决定的值 | 不能（`SOCtl.exception_values`、`swap_values`） |
| `SMCore.R7p` | 每个请求的读取区间（不含时间顺序） | 能看出读取区间顺序的交换（`SOCtl.swap_r7p`）；读取顺序正常、只交换所记请求的情形在 `jexec` 中无法表达 |
| `InstSrc`、`InstAttrib` | 按时间顺序的每条记录：所记请求、解析的字节、服务器同编号组的文本 | 能（`owner_swap`） |

## 4. 提前响应的事件对应（O-O1-6，分类审查）

本节是 #690 合入前的分类审查；形式化接入见第 8b 节。

1. **`W_early` 的分类。** `W_early` 写出 1xx 或提前最终响应，加入 `s_pre`，不改变日志、读位置与 `s_done`。按 `SOEvent.lab` 它被归为 `EvQuiet`。这是遗漏：它产生了响应，却不完成请求处理记录。需要新的标签（例如 `EvEarly`），在 `s_pre` 增长时给出。
2. **决定、写出与完成分开。** 请求处理记录在 `R1_rest`（读完内容，经 `W_take`）完成；提前响应在 `W_early` 决定并写出；`W_answer` 或 `W_switch` 把 `s_pre` 作为一组并入 `s_said`，`s_done` 加一。
3. **不重复计数。** `s_pre` 中已有最终响应时，`W_answer` 的前提要求不再写任何字节，只把已写出的提前组并入；`W_switch` 在这种情形下不能发生。已决定的组按 `HFMulti.vdone`（`s_done` 加上提前最终响应）计数，`W_early` 写出最终响应时它就加一，之后的 `W_answer` 不再改变它。`answers_seq` 在新定义下应改为对 `vdone` 陈述。
4. **产生了响应而请求处理没有完成。** 带关闭的提前最终响应之后（模式直接 `Halted`）与 `R1_drop` 放弃内容之后，请求不会读完，没有日志条目，`W_answer` 不会发生，提前组不进 `s_said`。这正是 ResponseProduced ∧ ¬RequestProcessingCompleted。它与空闲 408 不同：这里有正在处理的请求（`Bodying q` 中的头部）可作来源，空闲 408 没有请求级来源。
5. **对 `SORead` 的影响。** `inst_source` 只覆盖已经并入 `s_said` 的完整组。提前组在并入之前，客户端可能已经读完它（最终响应已到），这时 `recs_ok` 需要改用 `HFMulti.vgroups`。登记为 O-O2-2。
6. **正式对照。** HF 将在 #690 中加入三组见证（先 100 后读内容、提前最终响应后读完或放弃内容、带关闭的提前最终响应），见证名确定后建立对应。

## 4a. 产生者与归属编号的错配（SD357-F，SDII-F112 修正）

PH-42（`SMCore.inversion_r7p`）是响应队列倒置：按某一顺序读到的两个响应，是为相反顺序的请求产生的。`jexec` 中产生者是一个字段（`x_prod`）；在 `SORead` 的记录上它是一个位置：服务器的各组文本首尾相接地铺满输出（`SOHist.GSpans`），一条记录的产生者就是包含它字节的那一组。

- `groups_disjoint`：两组的区间不重叠。
- `misattributed_inst`：一条记录的字节落在另一个请求的组里，`InstSrc` 不成立。这就是新表示中的倒置：`InstSrc` 要求产生者与所记请求相同。
- `producer_mismatch_inst`（原名 `inversion_inst`）：两条记录记在请求 $i_0 < i_1$ 名下，字节分别落在产生者 $p_1 < p_0$ 的组里，`InstSrc` 不成立。这是产生者编号与归属编号错配的结构定理，不是读取顺序的定理：`rs` 只经 `In` 使用，没有规定两条记录的先后。
- `crossed_place`：在首尾相接的组上，$p_1 < p_0$ 使第二条记录的字节位于第一条之前（$e_1 \le a_0$）。所以线路上的出现顺序跟随产生者，不跟随所记的请求；若再要求第一条记录的字节在前，前提矛盾。

**F112 撤回的表述。** 此前写的“PH-42 的违反在新候选上仍是违反，而 `inst_attrib` 说 HF 的运行中没有这种违反”超出了证明，撤回。没有证明的有三件：PH-42 的读取顺序倒置在这里得到表示（`GSpans` 中响应组的线路顺序与它为哪个请求产生是同一个下标，需要分开表示，登记进 O-O1-2）；从 `jexec` 的 `x_prod` 到这里的位置的桥接；`InstSrc` 与 `InstAttribV` 在实际运行上的对应。PH-42 维持 SD-II-L 的条件性历史对应，不登记为已完成新候选迁移。这里的组仍按整组计；组内单条响应与写出区间的对应是第二部分的后续义务。

## 5. 待证明义务

| 编号 | 任务 | 内容 |
| --- | --- | --- |
| O-O1-1 | SD359 | 任意整条连接运行上 `JR1e`（没有拒绝时）；由 HS 主导，SD-II 提供 `WSpans`、`wfrec_run` 与 `JR1e` |
| O-O1-4 | SD353 | 已部分完成：完整组下的实例来源（`inst_source`），以及提前组的来源（`inst_early`）；剩余见 O-O2-1 |
| O-O1-5 | SD353 | PH-40 的响应方向事件在 HF 执行上的对应（未开始；`recs` 给出了响应方向的事件） |
| O-O1-6 | SD353 | 完成：`EvEarly`、`SK_early`，在 HF 见证上检查（`SOEarly`，第 8b 节） |
| O-O2-1 | SD353 | 以关闭结束的组（`Wrote ... true CClose`）与客户端读完后关闭（`MClosed`）的连接：`inst_source` 要求最终状态仍在读取、组以自身结束 |
| O-O2-2 | SD353 | 完成：`recs_ok`、`inst_source` 改用 `vgroups`、`vdone`；`inst_early`、`InstAttribV` |
| O-O2-3 | SD353 | 用 HS #703 的 `jrun_minvc` 去掉 `inst_source` 对 `Steady`（`STRun`）的依赖 |
| O-O2-4 | SD355 | 提前最终响应之后 `R1_drop` 放弃内容：这一步仍是 `EvQuiet`（`drop_quiet`），“请求已开始、处理未完成”需要自己的事件 |
| O-O2-5 | SD353 | 客户端在请求有记录之前或永远没有记录时读到提前组的整条连接见证（`InstAttribV` 的提前分支）；现有 HF 见证只有服务器一侧 |
| O-O1-2 | SD358 | PH-42 的忠实迁移：需要分开表示响应组的线路顺序、产生者请求编号与客户端所记请求编号；`jexec` 桥接；`InstSrc` 与 `InstAttribV` 的运行对应。现有的只是错配的结构定理（第 4a 节） |

## 6. 五个问题

1. **改善了哪项安全定义？** 响应归属：新增按来源的候选 `InstAttrib`，它比较实例与字节，而不只是同编号的值；边界一侧，写方区间取自客户端记录（`JR1e`），`WFrec` 成为 HF 的定理。
2. **哪种违反获得了新的独立安全意义？** 读取顺序正常、只交换所记请求的响应错配（`owner_swap`）：值匹配看不出，`InstSrc` 看得出，HF 排除它。
3. **哪些正常行为误判得到解决或被发现？** `SOEvent.lab` 把 `W_early` 归为 `EvQuiet` 的漏记已解决（`EvEarly`，第 8b 节）；尚无日志条目、或永远不会有日志条目的请求，其提前组不再被排除在实例来源之外（`inst_early`）。仍未解决：`R1_drop` 之后的一步仍是 `EvQuiet`（O-O2-4）。已登记、已决定、已写出不一致的正常运行（`registered_unwritten`、`written_undelivered`）不再需要额外假设。
4. **新增了哪些严格历史对应？** 没有。`producer_mismatch_inst` 只是产生者与归属编号错配的结构定理，没有表示 PH-42 的读取顺序（F112），PH-42 维持条件性对应。`recs` 是 PH-40 响应方向对应所需的事件，迁移本身仍是 O-O1-5。
5. **HS 获得了哪些可以直接使用的成果？** `wfrec_run`、`WSpans`、`JR1e`（O-O1-1 的接口），`inst_source`、`inst_entry`、`inst_early`、`InstAttrib`、`InstAttribV`（与 `HSGot.SimAttrib` 的序号依据互补：后者按序号比较值，前者给出字节来源）。

## 7. 局限

- `inst_source` 只覆盖最终状态仍在读取、组以自身结束的情形（O-O2-1）；空闲 408 的连接在客户端读到 408 后关闭，不在覆盖范围内。
- 提前组的来源只在服务器一侧的 HF 见证上检查了事件，客户端读到提前组的整条连接见证还没有（O-O2-5）；`R1_drop` 没有自己的事件（O-O2-4）。
- 组内单条响应与写出区间的对应、临时响应的顺序、提前组与后续正式响应的归并、关闭定界的组，属于第二部分（复审第四节）。
- SD354（关闭与执行前缀，拒绝与提前响应的整条连接运行）、SD356、SD358 本部分未做。
- `R1e`、`InstAttrib` 都没有冻结；DCore v0.3 不冻结。

## 8a. 评审整改（联合评审第四节）

**整改一：`InstAttrib` 绑定响应组的实际起点。** 评审版本的 `InstAttrib` 只要求存在某个前缀 `v0`，使 `v0 ++ w` 是客户端收到字节的前缀。若不同位置有相同的响应文本，这个 `v0` 可以选在别处，不能唯一定位第 $i$ 组。现在候选定义要求 `v0` 是前 $i$ 组的文本（`GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0`），并且 `v0 ++ w` 同时是服务器写出字节 `s_out` 的前缀。由 `HFMulti.gtexts_unique`，满足这两条的 `v0` 只有一个。`inst_entry` 与 `inst_attrib` 的结论相应加强。

**整改二：直接检验候选定义本身。** `owner_swap` 只检验抽象的 `InstSrc`，保留为局部对照。对 `InstAttrib` 本身新增三条回归：

| 回归 | 定理 | 结论 |
| --- | --- | --- |
| 正常顺序 | `pipeline_inst` | HF 流水线的实际运行满足 `InstAttrib` |
| 相同值、不同实例 | `swap_not_inst` | 在流水线的最终状态上，两条记录按正常顺序读取，但第一组的字节记在请求 1 名下、第二组记在请求 0 名下，两个响应都是 `ok3_r`：`InstAttrib` 不成立。理由是请求 1 名下的记录从位置 0 开始，而前 1 组的文本必须是 `ok3`（`gtexts_one`、`ok3_wrote` 与 `HFMulti.wrote_unique`） |
| 连接级响应 | `idle_inst` | `idle_crosses` 中记在请求 0 名下的 408：`InstAttrib` 成立，来源条目是 Idled 条目（`asked = false`） |

`idle_inst` 检验的是给定的那条记录，不是从运行中读出的记录：这条连接在客户端读到 408 后关闭（`MClosed`），`inst_attrib` 不覆盖它（O-O2-1）。

另外，`inst_source` 仍依赖与 `Steady` 等价的 `STRun`。HS #703 给出了沿 `JRun` 的不变式（`jrun_minvc`），之后可以复用以去掉 `Steady`，登记为 O-O2-3。

## 8b. 移植到 #690 之后的执行域（定向复审第三节）

`main` 合入 #690（cf9d89b7）之后，客户端可读的组是 `vgroups s = s_said s ++ [map fst (s_pre s)]`（`s_pre` 非空时），完整组的个数是 `vdone s = s_done s + (pre_final (s_pre s) ? 1 : 0)`。复审第三节的四项：

| 项目 | 结果 |
| --- | --- |
| `GTexts`：提前组并入后实际起点仍唯一 | 成立。`recs_ok` 与 `inst_source` 现在对 `firstn i (vgroups s)` 陈述 `GTexts`；`HFMulti.gtexts_unique` 是关于文本的纯引理，与组从哪里来无关。$i < s_\mathrm{done}$ 时 `firstn i (vgroups s) = firstn i (s_said s)`（`HFMulti.firstn_vgroups`），起点与移植前相同；提前组（$i = s_\mathrm{done}$）的起点是全部已回答组的文本（`inst_early` 中的 `GTexts (firstn i (c_sent k)) (s_said s) v0`），同样唯一 |
| `InstAttrib`：尚未完成请求日志登记的提前响应 | `InstAttrib` 本身限定为已回答的组（增加前提 $i < s_\mathrm{done}$，否则第 $i$ 条日志条目可能还不存在）。新增 `inst_early`：$i \ge s_\mathrm{done}$ 的记录只能是 $i = s_\mathrm{done}$ 且提前组已有最终响应，来源是客户端在位置 $i$ 发送的请求 `q`、`PreWell (req_method q) (s_pre s)`，字节落在提前组的文本内，不要求日志条目。所以请求还没有 `Took`、之后才有、或永远没有（带关闭的提前最终响应、放弃内容），都在覆盖之内。`InstAttribV` 把两个分支合为一个候选，`inst_attrib_v` 在 HF 运行上成立，`attrib_v_entry` 在已回答组上退回 `InstAttrib` 的条目结论 |
| `SOEvent.lab`：O-O1-6 | `sev` 新增 `EvEarly i`。`lab` 在日志、读位置、`s_done` 都不变而 `s_pre` 变长时给出 `EvEarly (s_done s)`，不再是 `EvQuiet`；`StepKind` 新增 `SK_early`（记下请求处于 `Bodying q`、$s_\mathrm{done}$ 等于日志长度、`s_pre` 多一项），`lab_early`。HF 见证上的检查：`early_event`（100 Continue）、`early_close_event`（带关闭的 417：`EvEarly 0`，`vdone` 为 1，此后日志永远为空） |
| 既有证明：保留原前提或需要新条件 | 没有任何定理增加 `NoPre`。见下表 |

| 定理 | 移植后 |
| --- | --- |
| `SOWrite` 全部 | 原样保留 |
| `SOEvent` 的轨迹定理（`procs_log`、`answers_seq`、`took_span`、`refused_span`、`idled_span`、`pass_span`、`minv_run`、`spans_le`、`msgs_wf`） | 陈述不变；`lab_quiet` 增加前提 `s_pre` 不变，证明中多一个 `SK_early` 分支 |
| `RecOK`、`recs_ok`、`inst_source` | 由 `s_said` 改为 `vgroups`，$i \le$ `vdone` |
| `inst_entry`、`InstAttrib`、`inst_attrib`、`src_kind` | 增加前提 $i < s_\mathrm{done}$（第 $i$ 条日志条目已回答）；提前组由 `inst_early`、`InstAttribV` 覆盖 |
| `pipeline_inst`、`swap_not_inst`、`idle_inst` | 陈述不变（这些状态中 `s_pre` 为空） |

`R1_drop` 之后的一步（`drop_quiet`）仍是 `EvQuiet`：“请求已开始、处理未完成”此时只能从状态（`Bodying q` 变为 `Halted`、日志不变）读出，登记为 O-O2-4。`answers_seq` 仍对 `s_done` 陈述：`EvAnswer` 是并入 `s_said` 的那一步；已决定的完整组个数是 `vdone`，在轨迹上由 `EvAnswer` 与带最终响应的 `EvEarly` 共同给出，这条对应还没有写成定理。

## 8. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD352-E 从客户端正式发送记录构造写方区间 | 完成：`client_wspans`、`wspans_unique`、`wspans_octets` |
| SD352-F 已登记、已决定、已写出 | 完成：`decided_written`、`registered_unwritten`、`written_undelivered` |
| SD352-G 完整 `WFrec` | 完成：`wfrec_run` |
| SD353-A 响应组字节区间 | 部分完成：完整组的区间（`inst_source`）；以关闭结束的组未覆盖 |
| SD353-B 单条响应与响应组 | 完成：`recs` 逐条记录，组是同一请求名下的记录 |
| SD353-C 实例来源与值匹配 | 完成：`inst_source`、`owner_swap`、`swap_values` |
| SD354 关闭与执行前缀 | 未开始 |
| SD355 提前响应的正式语义 | 部分完成：`EvEarly`、`inst_early`、`InstAttribV`（第 8b 节）；`R1_drop` 的事件见 O-O2-4 |
| SD357-D 正式归属候选 | 部分完成：`InstAttrib`、`inst_attrib`，`InstAttribV`、`inst_attrib_v`；未冻结 |
| SD357-E 请求级与连接级 408 | 完成：`src_kind` |
| SD357-F PH-42 迁移 | 部分完成：错配的结构定理 `misattributed_inst`、`producer_mismatch_inst`、`crossed_place`；读取顺序的表示、`jexec` 桥接与 `InstAttribV` 对应未证明 |
| SD356、SD358、SD360、O-SDIIO-1 | 未开始 |
