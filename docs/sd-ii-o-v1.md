# SD-II-O 报告：HF 正式执行上的事件表示与正式对照（第一轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮研究的问题：SD-II-N 证明了 HF 的处理记录与字节消费不是一一对应的。把两者分开之后，能否从 HF 自己的运行中读出一套记录，让同一套安全定义既接受 HF 的正常行为，又保持既有的历史对应？源码是 `theories/SOEvent.v`（事件表示与对应）与 `theories/SOCtl.v`（四类正式对照），登记是 `evidence/sd-ii-o/events.json`，检查程序是 `scripts/check-sd-ii-o.py`。全部 31 个定理在全局上下文下闭合（Print Assumptions）。第 11 节是对第一轮评审（SDII-F107 至 F111）的修订，第 0 节已按修订后的结论改写。

## 0. 结论

1. **新的事件表示直接从 HF 的运行读出（SD352-A）。** 服务器连接 `HFServerConn.SRun` 的每一步，按前后两个状态打上一个事件标签（`SOEvent.lab`）：作出一条日志条目（`EvEntry`，带这一步消费的区间）、排出（`EvPass`）、给出一组响应（`EvAnswer`）、其他（`EvQuiet`）。标签是状态的函数，所以带标签的运行 `SOEvent.TRun` 与 HF 的运行是一回事（`trun_srun`、`srun_trun`），没有为记录另加假设。从标签序列读出四种记录：
   - 处理记录 `procs`：恰好是服务器的日志（`procs_log`）；
   - 消费区间 `cons`：读方实际消费的字节；
   - 消息区间 `mspans`：每条处理记录一个区间，即它这一步的消费加上随后的排出；`msgs` 是其中非空的；
   - 响应记录 `answers`：每组响应按它所针对的日志条目编号。

   一条处理记录可以暂时没有消费（拒绝、空闲），后续消费可以不增加处理记录（排出），两者之间的对应是定理，不是表示上的约定。
2. **每种条目消费什么（SD352-B 至 D），对从 `sfresh` 出发的每次运行成立。**
   - `took_span`：`Took` 记录消费一个非空区间，区间里的字节就是这个请求的字节（`HFOctets.ReqOctets`）；
   - `refused_span`：`Refused` 记录要么不消费，要么当场越过整条消息（`HFSeq.PassedBy`）；
   - `pass_span`：排出消费一个非空区间、不作记录，并且总在一条 `Refused` 记录之后（`passing_refused`）；
   - `idled_span`：`Idled` 记录不消费字节。
3. **每条记录恰好一个消息区间，读方记录的良构由 HF 保证（SD352、SD359）。** `minv_run`：消息区间的个数等于日志长度，区间从 0 起首尾相接，除最后一条外都非空。所以 `msgs` 是全部区间或去掉最后一个空区间（`msgs_split`），第 $j$ 个消息就是第 $j$ 条记录的（`msgs_records`）。SD-II-N 中作为前提的读方良构（`SNSource.WFrec` 中读方的 `Contig` 与 `NonEmptyReads`）在 HF 的每次运行上都是定理（`msgs_wf`）。
4. **边界候选 `R1e`（SD359）。** `R1e w l` = `R1p w (msgs l)`：把 `R1p` 用在消息区间上。旧记录嵌入新表示（每次读是一条带自身区间的处理记录，`of_reads`）后，`R1e` 与过滤掉空读之后的 `R1p` 等价（`r1e_of_reads`；在 `NonEmptyReads` 下就是 `R1p` 本身，`r1e_embed`）。PH-01、PH-09、PH-23、PH-40 的边界事实在新表示上原样保持（`r1e_hist`），不需要额外前提。这是边界性质在数学上的迁移：`of_reads` 是抽象嵌入，不是 HF 执行的对应（第 11.4 节）。
5. **四类正式对照都没有误判（`SOCtl`）。** 证明层级不同，按实际证明列出（第 11.5 节）：

   | HF 执行 | 定理 | 消息区间 | 响应 | 结论 |
   | --- | --- | --- | --- | --- |
   | 正常流水线：两个 GET，依次读取并回答（整条连接，同一条运行） | `pipeline_joint` | 恰为客户端两条请求的区间 | `[0; 1]`，都来自请求级记录 | 同一条运行上 `R1e`、`RequestAttrib`、`ExceptionAttrib` 都成立 |
   | 拒绝，等待剩余字节，排出，回答 400（服务器连接） | `ctl_drain` | 一条，覆盖整条消息；拒绝那一步消费为零 | `[0]` | `R1e` 成立 |
   | 提前响应后关闭，请求没有消费完（服务器连接） | `ctl_early` | 没有（消费为零） | `[0]`，随后关闭写端（`WShut`） | `R1e` 成立 |
   | 空闲连接产生 408，没有请求处理记录（整条连接） | `ctl_idle`、`idle_judged` | 没有 | `[0]`，来源是连接级记录 | `R1e` 成立；`ExceptionAttrib` 成立，`RequestAttrib` 不成立；没有 SD 1.0 走私 |

   第三行是零消费的提前响应对照。SD-II-M 的 `SMCore.early_legit`（读方只消费请求的一段真前缀）在 HF 中表示不了，SD355 只部分完成（第 11.3 节）。
6. **响应来源按日志顺序（SD357-A）。** `answers_seq`：一次运行的响应记录恰好是 $0, 1, \ldots, n-1$，$n$ 是已回答的条目数；`answer_after`：每组响应都在它针对的记录作出之后。响应来源由日志条目决定，不由消费决定（与 `SNConn.answer_by_entry` 一致）。
7. **408 交叉的判断（SD357-B，HS #687 的见证）。** 判断只在当前边界候选 `R1e` 与归属候选之下成立：这条运行不违反 `R1e`，也不违反中间归属候选 `ExceptionAttrib`；它违反的是来源种类性质 `RequestAttrib`。`idle_judged` 在同一个定理里给出：客户端写出了一条 GET（`c_sent k = [gq]`、`c_out k = gu`），服务器什么也没收到（`s_all s = []`），读方没有消息（`msgs l = []`），日志里只有一条 Idled 记录，客户端把这个 408 记在第一个请求下。`RequestAttrib` 是模型对来源种类的要求，不是客户端内部的一个错误信念。依据（第 11.2 节）：RFC 9110 §15.5.9 规定 408 表示服务器没有及时收到完整请求，客户端有请求在途时可以重发；RFC 9112 §9.2 规定响应按顺序交给第一个未完成的请求，没有未完成请求时收到的数据不是有效响应。这里客户端有一个未完成请求，所以 RFC 9112 把 408 交给它。不是所有 408 都是连接级例外：`ctl_408_request` 给出一个请求级的 408（Refused 记录，`asked = true`），`ExceptionAttrib` 按记录种类而不是状态码区分两者（`kind_not_status`）。`RequestAttrib` 失败的安全意义取决于客户端随后的行为（例如是否重发非幂等请求），不在 DCore 中判断，登记为 O-O1-3。
8. **历史对应。** PH-01、PH-09、PH-23、PH-40 的边界事实经 `r1e_hist` 在新表示上保持，原有的历史定理与基线不变；这是数学迁移，HF 执行对应另行登记（PH-40 的响应方向事件对应登记为 O-O1-5，属 SD353）。PH-42（`SMCore.inversion_r7p`，条件性）没有迁移，继续由 `R7p` 保持（O-O1-2）。
9. **`ExceptionAttrib` 不保证实际响应来源（SDII-F107）。** 它只比较同一编号下的响应值（`exception_values`：客户端记录相同的两条连接被同样判断），看不出两个内容相同的响应实例是否交换（`same_values`）；`R7p` 在位置记录上能看出（`swap_r7p`）。所以 `ExceptionAttrib` 是中间归属候选，不替代 `R7p`；实例来源保证登记为 O-O1-4 与 O-O1-2。

## 1. 对照的执行语义（SD351）

对照的是 #681 合入后的 HF：`HFSeq.entry` 有 `Took`、`Refused`、`Idled` 三种条目；拒绝的许可是 `HFServerConn.MayRefuse`（在当前全部输入上由 `ServerSays` 允许，响应按 `AnswersFor` 分帧，408 要求 `k_late`，请求已经开始 `ReqBegun`）；`Idled` 只在没有请求开始、服务器已等够时作出，并且总是最后一条、服务器随即停止（`HFSeq.sequence_idled_last`）。HS 方面复用的是 #683、#685、#687 合入后的 `HSAttrib`：`log_bounds`、`RequestAttrib`、`ExceptionAttrib`、`exception_strict_iff`、`request_iff_no_idle_read`、`request_attrib_no_refusal`。它们的前提（`JRun`、`Steady`、`HeadKnown`）在本报告引用处逐条写出；`Steady` 只在空闲与流水线两条具体运行上用到，这两条运行 HF 已证明满足它。

## 2. 事件与记录（SD352-A）

| 事件 | 产生它的 HF 步骤 | 处理记录 | 消费区间 | 消息区间 |
| --- | --- | --- | --- | --- |
| `EvEntry a p q` | `W_take`（`Reads1` 作出条目 `a`） | 加一条 `a` | $p<q$ 时加 $[p,q)$ | 加 $[p,q)$ |
| `EvPass p q` | `W_pass` 且确有消费（`R1_passed`） | 不变 | 加 $[p,q)$ | 最后一个区间延长到 $q$ |
| `EvAnswer i` | `W_answer`、`W_switch` | 不变 | 不变 | 不变 |
| `EvQuiet` | 其余步骤（到达、结束、写出、关闭；不消费的 `W_pass`） | 不变 | 不变 | 不变 |

位置 `pos s` 是已消费的字节数，即 `s_all` 与 `s_in` 的长度差；`s_in` 总是 `s_all` 的后缀（`run_in`）。到达不改变位置。`step_kind` 把每一步归入上表的一行。

## 3. 每种条目的消费（SD352-B 至 D）

见第 0 节第 2 点。补充两点：

- `refused_span` 的两种情况正是 `HFSeq.R1_refuse` 的两支，第二种之后服务器继续读（`Reading`），第一种之后服务器在 `Passing` 或 `Halted`。
- 一条不消费的记录之后，下一条记录之前一定有排出：不消费的条目使服务器离开 `Reading`（`entry_empty`），而只有 `Reading` 能作出条目。这就是 `minv_run` 中“除最后一条外都非空”的来源。

## 4. 边界候选与历史（SD359）

`R1e` 只比较非空的消息区间。消费为零的记录（不排出的拒绝、空闲）没有消息区间，也不参与比较；它们只可能是最后一条记录（第 3 节）。这样，“每个条目一个非空区间”的旧假设（被 `SNConn.no_span_for` 否定）不再需要，而对齐关系由 `msgs_records` 保证。

边界候选的裁决留给后续轮次：本轮只说明 `R1e` 在四类正常行为上不误判、历史单元不退化。`R1e` 与客户端写出记录的一般对应（任意 `JRun` 上写方区间取自 `c_sent` 的文本）没有证明，登记为 O-O1-1。

## 5. 响应来源（SD357）

- **SD357-A：** `answers_seq`、`answer_after`。服务器日志的顺序就是响应的顺序：`H1Joint.ServerOrder` 所要求的内容在新表示上是 HF 的定理；它与 `jexec` 上 `ServerOrder` 的形式对应没有证明（O-N3-4 的服务器一半）。客户端一侧的 `ClientFinal` 仍是 O-N3-4。
- **SD357-B：** 第 0 节第 7 点。
- **SD357-C：** 整条连接上的归属直接用 HS 的结论：`pipeline_attrib` 用 `request_attrib_no_refusal`，`ctl_idle` 用 `exception_strict_iff` 与 `request_iff_no_idle_read`。

## 6. 四类正式对照

见第 0 节第 5 点的表。四条都是 HF 的运行：前三条是服务器连接的 `TRun`，状态逐步写出；第四条取自 HF 已有的整条连接运行 `idle_crosses`，服务器一半由 `jrun_srun` 得到，记录由 `msgs_none`（什么都没收到就没有消息，由 `spans_le`：消息区间不超过已消费的位置）与 `answers_seq` 读出。客户端写出的区间：流水线是两条 GET 的文本，拒绝与提前响应是完整的 POST（`half_post` 加上请求体剩余的 `llo`），空闲是没有送达的 GET。

## 7. 待证明义务与登记的问题

| 编号 | 任务 | 内容 |
| --- | --- | --- |
| O-O1-1 | SD359 | 任意 `JRun` 上，写方区间取自客户端 `c_sent` 的文本（`HFMulti.conn_request_text`），`R1e` 在没有拒绝的运行上成立 |
| O-O1-2 | SD358 | PH-42 迁移：`SMCore.R7p` 的 `jexec` 与新表示上的归属候选的对应；`ExceptionAttrib` 只按值比较，看不出实例交换（`swap_r7p`），对应必须经过实例来源（O-O1-4） |
| O-O1-3 | SD357-B | `RequestAttrib` 失败（来源种类不一致）的安全意义：取决于客户端随后的行为，例如重发非幂等请求 |
| O-O1-4 | SD353 | 响应实例的来源：响应组的字节区间（`HSSpan`）与 HS 的响应组消费区间（`HSTrack.group_run`、`HSChain.groups_run`）接入新表示，区分同编号值匹配、实例来源与交付正确性；单条响应与响应组的来源区分 |
| O-O1-5 | SD353 | PH-40 的响应方向事件在 HF 执行上的对应（`r1e_hist` 只迁移了边界事实） |
| O-N3-4 | SD357 | 客户端对最终响应的判断推出 `ClientFinal`（沿用） |
| O-N3-6 | SD354 | 拒绝、排出之后继续读取下一条请求的完整连接运行（沿用；`ctl_drain` 排出后回答并关闭） |
| O-SDIIO-1 | SD-II-O | 代理重新生成的字段由后续线路承担安全保证（沿用） |

登记的语义问题（不加入 DCore，不判定为请求走私）：

- **协议归属完整性**（HF #686）：双方是否把同一段字节交给同一个协议。
- **内容截断**（HS F121）：响应边界与响应归属都正确时，服务器决定的正文仍可能没有完整写出（`s_said` 与 `s_out` 不同）。这与边界完整性、响应归属分开，等 HF-III-H3 定义实际写出的响应之后独立判断；不据此修改 SD 1.0。

## 8. 五个问题

1. **改善了哪项安全定义？** DCore 的底层事件表示：处理记录、消费区间、消息区间、响应记录分开，直接从 HF 的运行读出；边界候选 `R1e` 是消息区间上的 `R1p`。
2. **哪种违反获得了新的独立安全意义？** 来源种类不一致（`RequestAttrib` 失败而 `ExceptionAttrib` 成立）在当前候选下与边界失步分开（`idle_judged`），并且按记录种类而不是 408 状态码判断（`kind_not_status`）。同编号值匹配与实例来源也分开了：`ExceptionAttrib` 不保证后者（`swap_r7p`）。
3. **哪些正常行为误判得到解决或被发现？** 四类：流水线、拒绝后排出、提前响应后关闭、空闲 408，在新表示上都不误判（第 6 节）。旧表示表示不了的后两类（`SNConn.no_span_for`）现在可以表示。
4. **新增了哪些严格历史对应？** 没有。四项边界事实在数学上迁移到新表示（`r1e_hist`，无额外前提），HF 执行对应未证明（PH-40 为 O-O1-5）；PH-42 保持在 `R7p` 上（O-O1-2）。
5. **HS 获得了哪些可以直接使用的成果？** `msgs_wf`（读方记录良构是 HF 的定理）、`took_span`（`Took` 的区间就是请求的字节）、`answers_seq`（响应按日志顺序）、`idle_judged` 与 `kind_not_status`（408 交叉在当前候选下的判断，以及请求级 408 对照）、`swap_r7p`（值匹配不足以保证实例来源）。

## 9. 局限

- 只有服务器一侧的记录直接取自运行；客户端写出的区间在对照中按具体文本给出，一般对应是 O-O1-1。
- 拒绝、提前响应、请求级 408 三条对照是服务器连接的运行，不是整条连接的运行；整条连接上的对照是流水线与空闲。拒绝与提前响应的完整 `JRun` 版本留到下一轮。
- 提前响应只有零消费的形式；真前缀消费在 HF 中表示不了（第 11.3 节）。
- 响应归属只按值比较，实例来源没有保证（O-O1-4）。
- `R1e` 与响应归属候选都没有冻结；DCore v0.3 不冻结。
- SD353、SD356、SD358、SD360 只部分完成或未开始，见第 10 节。

## 10. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD351 对照 #681 合入后的 HF 执行语义 | 完成：第 1 节 |
| SD352-A 处理条目与消费区间的独立表示 | 完成：`TRun`、`procs`、`cons`、`mspans`、`answers` |
| SD352-B `Took` 与请求消费区间 | 完成：`took_span` |
| SD352-C `Refused` 与后续排出 | 完成：`refused_span`、`pass_span` |
| SD352-D `Idled` 与无请求处理事件 | 完成：`idled_span`、`ctl_idle` |
| SD353-A 复用 HS 的响应组字节区间 | 未开始：O-O1-4 |
| SD353-B 区分响应组和单条响应的来源 | 部分完成：`EvAnswer` 按组记录来源；单条响应未区分 |
| SD354 正常关闭、放弃、等待与执行前缀 | 部分完成：`ctl_early`（关闭写端）、`ctl_drain`（等待）；执行前缀未证明 |
| SD355 在 HF 正式执行中重建提前响应 | 部分完成：`ctl_early` 是零消费对照；真前缀消费在 HF 中表示不了（第 11.3 节） |
| SD356 接入 R3tc、R3h | 未开始 |
| SD357-A 日志顺序到响应来源 | 完成：`answers_seq`、`answer_after` |
| SD357-B 用 Idled 的 408 检验响应归属误判 | 完成（限当前候选）：`idle_judged`、`ctl_408_request`、`kind_not_status` |
| SD357-C 对接 HS 流水线响应归属 | 部分完成：`pipeline_joint`；实例来源未保证（O-O1-4） |
| SD358 新事件表示与 Dom02 的兼容性 | 未开始：O-O1-2 |
| SD359 边界与归属候选 | 部分完成：`R1e`、`r1e_embed`；未冻结 |
| SD360 给 HS 的定义与局部定理 | 部分完成：第 8 节第 5 点 |
| O-SDIIO-1 代理重新生成字段 | 未开始 |

## 11. 第一轮评审的修订（SDII-F107 至 F111）

### 11.1 SDII-F107：同编号值匹配不是实际响应来源

三件事要分开：同编号的响应匹配（客户端为请求 $i$ 记下的响应，与服务器为第 $i$ 条日志条目决定的响应相等）、响应实例的来源（客户端记下的那个响应，是由哪一段服务器写出的字节解析出来的）、交付正确性（每个请求拿到的是为它产生的那个实例）。

- `exception_values`：`ExceptionAttrib k s` 只通过 `c_got k` 与 `c_sent k` 依赖客户端。两条客户端记录相同的连接，被同样判断，无论记录是怎样得到的。
- `same_values`：流水线上两个响应是同一个值（`ok3_r`），`s_said two_s` 的第 0 组与第 1 组相等。这是形式对照：即使两组响应的字节被交换取用，`c_got` 也不变，`ExceptionAttrib` 的判断也不变。
- `swap_r7p`：`SMCore.R7p` 在位置记录 `jexec` 上能看出实例交换：第一个请求读到第二个响应的区间时 `R7p` 失败。

所以 `ExceptionAttrib` 看不出实例交换。撤回第一轮中“归属候选采用 `ExceptionAttrib`”的说法：它是中间归属候选，不替代 `R7p`。HS 的响应组消费区间（`HSTrack.group_run` 在 main 上，`HSGot.steady_said_sim` 随 #689）可能给出独立于值的来源依据：每组响应对应客户端读取的一段字节。是否足够由 SD353 判断；本轮没有证明，登记为 O-O1-4，PH-42 的迁移依赖它（O-O1-2）。

### 11.2 SDII-F108：408 的结论限于已证明的部分

- 依据：RFC 9110 §15.5.9 规定 408 表示服务器没有在准备等待的时间内收到完整请求；客户端有请求在途时可以重发，当前连接不可用时用新连接。RFC 9112 §9.2 规定响应按顺序属于第一个未完成的请求；没有未完成请求时，收到的数据不是有效响应。
- 结论限于当前边界候选 `R1e` 与归属候选：`idle_judged` 不违反 `R1e` 与 `ExceptionAttrib`，违反 `RequestAttrib`。`RequestAttrib` 是模型对来源种类的要求，不是客户端内部观察到的一个错误信念。
- `idle_judged` 在定理中直接给出 `c_sent k = [gq]`、`c_out k = gu`、`s_all s = []`。
- 对照：`ctl_408_request` 是服务器连接上的一个请求级 408。服务器收到一条 GET 的开头，输入结束（`ELost`），配置允许放弃（`k_late`），按 `HFDuplexEx.cut_get_ended` 的判断以 408 拒绝，日志是 Refused 记录（`asked = true`），回答 408 并关闭。`kind_not_status` 把它与 `idle_crosses` 中 Idled 记录的 408 并列：两者都在编号 0 上回答 408，记录种类不同。所以不能把所有 408 都自动视为连接级例外。

### 11.3 SDII-F109：提前响应只有零消费的形式

`ctl_early` 作为零消费的提前响应对照，SD355 标为部分完成。审查 HF 是否允许处理结束后消费一段非空真前缀（以 HF-III-H #690 的 `s_pre` 与 `W_early` 核对）：

- `W_early` 在 `s_mode = Bodying q` 时写出 1xx 或提前的最终响应；进入 `Bodying` 的 `R1_head` 与 `W_early` 都不改变 `s_in`，`s_pre` 在输出一侧。
- 请求只在正文读完之后记录（`R1_rest`，消费整条消息）；`R1_drop` 从 `Bodying` 到 `Halted`，不消费；`cl = true` 的提前最终响应进入 `Halted`，不消费。
- 所以 #690 之后，每条处理记录的消费仍是整条消息或零；`took_span`、`refused_span`、`pass_span` 不受影响。

结论：`SMCore.early_legit` 那样的读方区间（只消费请求的一段真前缀）在 HF 中表示不了。这是 HF 的粒度抽象，不是协议限制：RFC 9110 §15 与 RFC 9112 §9.6 允许服务器读了一部分正文之后关闭。关闭之后读指针停在哪里不可观察，HF 不区分停止位置。旧见证 `early_legit` 是更抽象的模型，不是不准确；没有为保留它修改 HF。若 SD-II 以后需要区分停止位置，再向 HF 提出新的功能需求。

### 11.4 SDII-F110：历史迁移

`r1e_hist` 不再带 `NonEmptyReads` 前提：`SLHist.inside` 与三类历史事实所涉及的读本身非空，过滤空读不影响它们（`filter_keep`、`r1e_of_reads`）。逐项：

| 历史单元 | 原定理与基线 | 新表示上 | HF 执行对应 |
| --- | --- | --- | --- |
| PH-01 | 保持 | 边界事实经 `r1e_hist` 保持 | 未证明（`of_reads` 是抽象嵌入） |
| PH-09 | 保持 | 同上 | 未证明 |
| PH-23 | 保持 | 同上 | 未证明 |
| PH-40 | 保持 | 同上 | 未证明；响应方向的事件对应登记为 O-O1-5（SD353） |
| PH-42 | 保持在 `R7p` 上 | 未迁移 | O-O1-2 |

历史违反不必是符合 RFC 的执行：它们是边界性质的反例，迁移只说明新候选仍然拒绝它们。

### 11.5 SDII-F111：四类对照按实际证明层级

| 对照 | 运行 | 已证明 |
| --- | --- | --- |
| 流水线 | 整条连接 `Steady cl2 origin2 (two_k, two_s)`，服务器一半是 `TRun origin2 sfresh l two_s` | `pipeline_joint`：同一条运行上 `c_sent = [gq; gq]`、`c_out = gu ++ gu`、日志两条 `Took gq`、`msgs = cons = w2`、`answers = [0; 1]`、`R1e w2`、`RequestAttrib`、`ExceptionAttrib` |
| 拒绝后排出 | 服务器连接 `TRun c0` | `ctl_drain`：`R1e`、消息区间与响应记录；没有整条连接与归属 |
| 提前响应后关闭 | 服务器连接 `TRun c0` | `ctl_early`：`R1e`、零消费、响应记录；没有整条连接与归属 |
| 空闲 408 | 整条连接 `idle_crosses` | `ctl_idle`、`idle_judged`：`R1e`、`ExceptionAttrib`、`StrictAttrib`、非 `RequestAttrib`、无 `ChainSmuggling` |

拒绝与提前响应的完整 `JRun` 版本留到下一轮（SD354）。
