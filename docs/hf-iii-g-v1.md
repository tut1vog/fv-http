# HTTP 协议形式化 HF-III-G（HF151–HF160）：协议切换与隧道

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-f-v1.md`](hf-iii-f-v1.md) 与 HS-O44 的定义修改（[`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)）之后，对应 RFC 9110 §7.8（Upgrade）、§9.3.6（CONNECT）、§15.2.2（101）与 RFC 9112 §6.1、§6.3、§9。研究对象是一条 HTTP/1.1 连接离开 HTTP 的那一刻：谁可以切换、切换时双方的状态怎样变化、切换前后的字节归谁、切换之后为什么回不去，以及 CONNECT 隧道中介的盲转发与关闭。

新增两个 Rocq 文件，修改三个已有定义的前提（按首次评审 HF-F91–F96 整改，见第 9 节）。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2489 -->共 2489 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFDuplex.v` | HF151 | 服务器切换响应组的合法条件 `SwitchOk`；协议标识的语法 `ProtoOk` 与比较 `SameProto` |
| `theories/HFServerConn.v`、`theories/HFConn.v` | HF151 | `W_switch` 要求 `SwitchOk`；`acts_run`、`trip_conn` 相应增加前提 |
| `theories/HFSwitch.v` | HF151–HF156、HF159、HF160 | 两端的切换条件与不可逆性；新协议契约 `proto`；带新协议字节的联合执行 `GStep`；与 HF-III-C 联合执行的关系；上下行字节边界；隧道中介 `TStep` |
| `theories/HFSwitchEx.v` | HF157–HF160 | 具体字节上的见证与回归：提前发送被读成 HTTP、`GRun` 推不出 `JRun`、流水线请求留在新协议输入中、三个时刻、CONNECT 200 与 403、隧道关闭的成功与失败 |

任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF151 | 服务器切换的合法条件与切换步骤 | `HFDuplex.SwitchOk`；`W_switch`；`server_switch`、`refused_not_tunnel`、`wrote_tunnel` |
| HF152 | 客户端切换的条件与切换的三种状态 | `client_switch`；`SwPending`、`SwRefused`、`sw_cases`、`sw_apart` |
| HF153 | 切换后的不可逆性；带新协议字节的联合执行 | `server_over`、`server_switched`、`client_over`；`proto`、`GStep`、`jrun_grun`、`grun_jrun`、`grun_ends`、`grun_inv`；`HFSwitchEx.grun_not_jrun` |
| HF154 | 新协议字节的发送资格 | `EarlyOk`、`EarlyPermitted`、`refused_no_early`、`pending_needs_permit`、`switched_early`；`HFSwitchEx.strict_no_early` |
| HF155 | 上行与下行的切换边界 | `up_split`、`up_cut`、`switch_boundary`、`down_server` |
| HF156 | 切换请求后面还有流水线请求时的上行边界；三个时刻 | `pipelined_cut`；`HFSwitchEx.decided_not_written` |
| HF157 | 服务器不切换时提前发送的新协议字节 | `HFSwitchEx.early_read_as_http` |
| HF158 | 服务器切换时流水线请求的归属；CONNECT | `HFSwitchEx.pipelined_into`、`HFSwitchEx.connect_e`、`HFSwitchEx.connect_refused` |
| HF159 | 隧道中介的盲转发 | `TStep`、`TRun`、`tunnel_blind`；`HFSwitchEx.tunnel_e` |
| HF160 | 隧道的关闭；规范追溯与本报告 | `tunnel_flushed`、`fail_basis`、`fail_covers`、`close_covers`、`tunnel_closed`、`TSettled`、`tunnel_settle_any`；`HFSwitchEx.tunnel_fail_e`、`HFSwitchEx.no_early_close`、`HFSwitchEx.no_early_fail`；第 6 节 |

## 0. 结论

1. **服务器切换的合法条件。** HF-III-C 的服务器写出 `CTunnel` 分帧的响应组（101，或对 CONNECT 的 2xx）后进入 `WSwitched`（`W_switch`）。这一步现在要求 `HFDuplex.SwitchOk`：
   - 组内每条响应（临时响应与最后一条）都不带 Content-Length 与 Transfer-Encoding（RFC 9110 §8.6、§9.3.6，RFC 9112 §6.1、§6.2；条目 192、RFC 9112 条目 53）。这是发送方的生成义务，与客户端的隧道分帧 `RB_tunnel` 分开。
   - 最后一条是 101 时：请求不是 HTTP/1.0（条目 120、323，HF-Q78）；101 带非空的 Upgrade（条目 113、327）；其中每一项符合 §7.8 的 `protocol-name ["/" protocol-version]` 语法（`ProtoOk`），并与请求的 Upgrade 中的某一项相同：协议名不区分大小写、版本逐字节相同（`SameProto`，条目 112、114）；Connection 带 `upgrade`（条目 119）；请求带 100-continue 时同组中有 100（条目 121，HF-Q77）。
   - 101 可以不按客户端的偏好顺序选择协议（条目 115），`SwitchOk` 对此不加约束；多个协议层同时切换时的层次升序（条目 113 的后半）相对于协议的外部层次关系，由联合执行的 `Layered` 表达（第 3 条）。

   由此，切换的服务器只在它取到的最后一个请求上切换，方法和组的最后状态满足 `tunnel`，101 回答的请求提出过 Upgrade（`server_switch`）；拒绝记录本身不能以 `CTunnel` 写出（`refused_not_tunnel`）。
2. **客户端切换的三种状态。** 客户端最后发出的请求提出切换（Upgrade 或 CONNECT）时，这次切换处于三种状态之一（`sw_cases`、`sw_apart`）：
   - 等待（`SwPending`：请求仍在等待回答）；
   - 成功（`MSwitched`：客户端读到了自己请求的 101 或 CONNECT 2xx，方法与状态满足 `tunnel`，`client_switch`）；
   - 被拒绝（`SwRefused`：请求已得到回答而没有切换）。

   客户端侧的「忽略 CL/TE」（条目 193）由已有的 `CTunnel` 分帧体现。
3. **新协议的契约。** HTTP 只说客户端什么时候还不能使用新协议（§7.8：「A client cannot begin using an upgraded protocol on the connection until it has completely sent the request message」），没有说什么时候可以；这是新协议的事。联合执行以新协议的契约 `proto` 为参数：
   - Upgrade 请求上可否提前发送（`p_up_early`）；
   - CONNECT 请求上可否提前发送（`p_cn_early`）；
   - 等待中的切换请求后面可否流水线发送 HTTP 请求（`p_pipe`）；
   - 新协议能否接受原请求的语义（`p_honor`，条目 118）；
   - 协议的层次关系（`p_below`，条目 113）。

   `loose` 允许 HTTP 不禁止的一切，它的运行是宽松的抽象执行域；一次运行对某个新协议合规，是指它是这个协议契约下的运行。服务器切换的那一步要求 `p_honor` 与 `Layered`（`SwitchFits`），客户端在等待中的切换请求后面发送新请求要求 `p_pipe`（`PipeOk`）。
4. **新协议字节的发送资格。** `GStep` 在两个方向各加一条流：客户端写出的、不是 HTTP 的字节 `g_cu`，服务器切换后写出的字节 `g_su`；两端的 HTTP 步骤仍是原来的 `KStep`、`SStep`。客户端写新协议字节的条件 `EarlyOk`：HTTP 输出已写完，并且
   - 已切换成功（`MSwitched`）：此时资格由实际切换的那个请求决定，与之后是否还流水线发送过普通请求无关（`switched_early`；`pipelined_into` 中最后发出的请求是 GET，客户端仍可发送）；或者
   - 切换仍在等待，且协议许可提前发送（`EarlyPermitted`：CONNECT 看 `p_cn_early`，Upgrade 看 `p_up_early`）。完全发出请求只是必要条件（`pending_needs_permit`）。

   切换被拒绝之后，不能再依据这次请求发送新协议字节（`refused_no_early`；回归 `connect_refused`）。不许可提前发送的协议（`strict_p`，例如 WebSocket，RFC 6455 §4.1 要求客户端等待服务器的握手响应）下，提前发送那一步不可达（`strict_no_early`）。服务器只在 `WSwitched` 且 HTTP 输出写完之后写新协议字节。
5. **与 HF-III-C 联合执行的关系。** 三条具体定理：
   - 每个 HF-III-C 的 `JRun` 都是宽松域中不带新协议字节的 `GRun`（`jrun_grun`）。
   - 反过来，没有新协议字节、客户端也没有结束新协议发送的 `GRun` 就是一个 `JRun`（`grun_jrun`）。
   - 一般的 `GRun` 只能分别投影出两端的 `KRun`、`SRun`（`grun_ends`），两端合起来不是 `JRun`：`grun_not_jrun` 中服务器日志的第 1 个位置是一个请求，而客户端只发出了一个 HTTP 请求，HF-III-D 的 `HFMulti.conn_asked` 不成立。

   因此 HF-III-C、D 与 HS-O44 中只关于一端的结论在 `GRun` 上直接成立；关于两端对应的结论（`conn_asked`、`conn_requests`、`conn_responses`，以及 HS 中基于 `JRun` 的 `hs_conn_no` 等）不能自动推广到 `GRun`，需要在 `grun_jrun` 的条件下使用或重新证明（第 2.3 节的表）。
6. **字节边界（上行）。** 服务器日志都是请求记录、读到的请求不多于客户端发出的请求时，服务器尚未消费的输入是「客户端后面那些请求的文本，接新协议字节」的开头（`up_split`）。合成的 `switch_boundary`：服务器已切换（`SwitchedOn`）且日志都是请求记录时，
   - 客户端没有在切换请求后面再发 HTTP 请求，服务器剩下的输入就是客户端新协议字节的开头；
   - 否则它以下一个请求的完整文本开头。

   「日志都是请求记录」是这些结论的前提：先拒绝一个请求、继续读取（`E_goes`）、再在后一个请求上切换的运行不在覆盖范围内（第 4 节）。
7. **字节边界（下行）与三个时刻。** 服务器切换分三个时刻：
   - 决定切换：`W_switch` 一步，日志、响应组与 `WSwitched` 已记下，101 的文本还在 `s_left` 中；
   - 切换响应写完：`s_left = []`；
   - 新协议开始写出：`g_su` 非空，`G_su` 要求前两者。

   `decided_not_written` 是第一个时刻成立而后两个不成立的状态。服务器写了新协议字节时，线路上的字节是「它全部响应组的文本（`HFMulti.Replies`），接新协议字节」（`down_server`）。客户端在哪里切开这条流是 HF-R6。
8. **切换点上的协议归属（见证）。** 两条见证都在新协议 x-early 的契约 `xp` 下合规：它许可 Upgrade 请求上提前发送（不许可 CONNECT 上），允许流水线，接受任何请求。它们不是对 WebSocket 或其他具体协议的合规结论：x-early 自身的语法与语义、它是否读取或接受交给它的字节，都没有形式化。
   - **流水线请求留在新协议的输入中（`pipelined_into`）。** 客户端在 Upgrade 请求后面流水线发送一个 GET；服务器在 Upgrade 请求上切换，GET 的完整文本留在服务器此后属于新协议的输入中（`pipelined_cut`）。客户端读到 101 后也切换，它的 GET 仍在等待队列中，不会再有 HTTP 回答（`client_over`）。新协议是否读取、接受这段字节没有形式化。
   - **提前发送的新协议字节被读成 HTTP（`early_read_as_http`）。** 客户端发出 Upgrade 请求后、收到回答前就写新协议字节（`xp` 许可）；这些字节正好是一个 GET 的文本。服务器选择不切换（条目 111），把它们作为第二个 HTTP 请求取走。

   | 命题 | 结论 |
   | --- | --- |
   | 两条执行在 `GRun xp` 中可达 | 已证明 |
   | 两条执行符合 HF 的抽象切换模型与 `xp` 契约 | 成立 |
   | 两条执行符合完整的 WebSocket 协议 | 不成立：WebSocket 不许可提前发送（`strict_no_early`） |
   | 存在允许这种行为的具体升级协议 | 尚未证明 |
   | 这些执行构成请求走私 | 尚未判定 |

   两条见证说明：在当前的抽象协议模型中，发送方与接收方可以对同一段字节属于哪个协议作出不同的解释。这是给安全专家的线索。
9. **CONNECT。** CONNECT 得到 200 时两端都切换，客户端在隧道中发送的字节就是服务器在 HTTP 文本之后读到的字节，服务器的新协议字节写在 200 之后（`connect_e`）。得到 403 时不形成隧道：两端仍是 HTTP，切换处于被拒绝状态，客户端不能发送新协议字节，可以发送下一个 HTTP 请求（`connect_refused`）。
10. **隧道中介。** 每个方向上中介发出的字节都是它从另一侧收到的字节的开头（`tunnel_blind`）。关闭分为：
    - 检测：`T_detect`，一侧已结束；
    - 尝试：转发，或一次明确的失败事件 `T_ufail`、`T_dfail`。失败只在关闭阶段、数据来源的一侧已经结束、且还有未转发的数据时发生（`fail_basis`），失败之后不再向那一侧发送。已结束的一侧不再有新数据，所以一次失败覆盖这一侧此后关闭时的全部待处理数据（`fail_covers`、`close_covers`）；关闭之前的失败不能解除后来数据的义务（HF-F94-R1，回归 `no_early_fail`）。
    - 关闭两端：`T_close`。对每个已结束的一侧，要求它来的数据都已转发，或者尝试已失败（`tunnel_flushed`）；剩下的数据被丢弃，关闭后什么都不再变化（`tunnel_closed`）。

    完成契约 `TSettled` 要求一侧结束后中介已关闭。任何运行都有满足它的延伸（`tunnel_settle_any`）；这不是任意执行最终关闭的活性证明。具体运行包括：成功转发后关闭（`tunnel_e`）；尝试失败、`ab` 未交付即关闭（`tunnel_fail_e`）；既没有转发也没有失败就关闭不是合法的一步（`no_early_close`）。中介在两侧都打开时自行关闭（`T_drop`），RFC 没有规定，不加约束。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点

| 已有定义 | 阶段 | 本阶段的用法 |
| --- | --- | --- |
| `RSer.tunnel`、`CTunnel` 分帧，`HFAssoc.Replied`、`HFMulti.Wrote` | HF-III-A、HF-III-D | 101 与 CONNECT 2xx 的分帧；`wrote_tunnel` |
| `HFDuplex.offers_upgrade`、`Told` | HF-III-A | Upgrade 请求的判定；`SwitchOk` 放在 `Told` 之后 |
| `HFServerConn.SStep` 的 `W_switch`、`WSwitched`，`HFClientConn.KStep` 的 `MSwitched` | HF-III-C | 两端的切换步骤；本阶段只给 `W_switch` 加 `SwitchOk` |
| `HFConn.JRun`、`FinFrom`、`WriteEnded`、`SendEnded` | HF-III-C、HS-O44 | `GStep` 的两端步骤与 FIN 对应；`grun_jrun` |
| `HFSeq.Sequence`、`Texts` | HF-III-C | 上行边界 `seq_cut` |
| `HFMulti.Replies`、`si_said`、`conn_asked` | HF-III-D、HS-O44 | 下行边界 `down_server`；反例 `grun_not_jrun` |
| `HFServerRead.ending` | HF-III-A | 隧道两侧的结束 |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 切换的服务器写出的响应组满足 `SwitchOk`，用 `CTunnel` 分帧，回答的是它取到的最后一个请求（`server_switch`）；每条响应都有严格文法下的文本（`Replied`）。
- 切换的客户端读到的是它自己请求的回答（`client_switch`）。
- 客户端只在切换成功后，或切换等待中且协议许可时发送新协议字节（`EarlyOk`）。
- 隧道中介发出的字节是另一侧字节的开头（`tunnel_blind`）。

### 2.2 充分性：规约允许的行为是否都能产生？

- 在宽松域 `loose` 中，HF-III-C 的全部联合执行都在其中（`jrun_grun`）。
- 在具体契约 `xp` 下，以下行为都可达：不切换（条目 111）、协议许可的提前发送、切换请求后的流水线、Upgrade 切换、CONNECT 隧道与 CONNECT 被拒（第 3 节）。
- `SwitchOk` 的每一项都来自一条 MUST 或 MUST NOT。101 可以选择请求中任意子集的协议、不按偏好顺序。已有见证全部在新前提下重新编译通过，没有一条需要修改（第 8 节）。
- 隧道中介可以在任意时刻转发任意长度的已收字节；尝试可以成功或失败；两侧可以以 FIN 或丢失结束（`tunnel_e`、`tunnel_fail_e`）。

### 2.3 可组合性：结论能否在更大的执行中使用？

1. 合规前提的继承：两端的 HTTP 步骤原样是 `KStep`、`SStep`，HF-III-C 的全部步骤前提（包括 HS-O44 的 `FinFrom`）在 `GStep` 中继承。新增的两条流各有替代条件：
   - 客户端的 `g_cu` 用 `EarlyOk` 代替 HTTP 的发送条件。角色差异：新协议的字节不受 HTTP 文法约束。替代条件是 §7.8 的「请求完全发出」，加上切换成功或协议许可。
   - 服务器的 `g_su` 只在 `WSwitched` 且 HTTP 输出写完后写出。
   - 新协议本身的文法与语义不表达，由契约 `proto` 代表。
2. 已有连接结论在 `GRun` 上的适用（HF-F95）：

| 结论 | 在 `GRun` 上 | 依据 |
| --- | --- | --- |
| 单端的运行结论：HF-III-C 的 `client_texts`、`server_log`、`run_inv`、`si_said`；HS-O44 的 `log_idled`、`idled_closes`、`refused_begun`；本阶段的 `server_switch`、`client_switch`、`server_over`、`client_over` | 直接继承 | `grun_ends` |
| 两端对应的结论：`HFConn.conn_requests`、`conn_fin`；`HFMulti.conn_asked`、`conn_responses`、`conn_log_split`；HS 的 `hs_conn_no` 等以 `JRun` 为前提的结论 | 只在没有新协议字节时继承 | `grun_jrun` |
| 同上，一般情形 | 不成立，需要重新陈述并证明 | `grun_not_jrun`（`conn_asked` 失败） |
| 本阶段的边界结论 | 已在 `GRun` 上证明 | `up_split`、`switch_boundary`、`down_server` |

3. 隧道中介 `TStep` 是一个中介两侧的独立模型，没有与 HF-III-F 的代理联合执行 `PStep` 或 `GStep` 组合（HF-R7）。

## 3. 模型内见证与回归

| 见证 | 运行 | 说明 |
| --- | --- | --- |
| `early_read_as_http` | 客户端发出 Upgrade: x-early 的 GET，随即写新协议字节（恰为 `GET /` 的文本）；服务器取走两个 HTTP 请求，没有切换 | HF157；`xp` 许可提前发送 |
| `strict_no_early` | 同一请求，在不许可提前发送的契约下，切换未成功时提前发送不满足 `EarlyOk` | HF-F91 的反向回归 |
| `grun_not_jrun` | `early_read_as_http` 的状态不是 `JRun` 的状态 | HF-F95 |
| `decided_not_written` | 服务器已决定切换，101 还没写出，没有新协议字节 | 三个时刻 |
| `pipelined_into` | 客户端在 Upgrade 请求后流水线发送 GET；服务器写出 101 后切换，GET 的文本留在输入中；客户端读到 101 后切换，GET 仍在等待，客户端仍可发送新协议字节 | HF158；HF-F91 的正向回归 |
| `connect_e` | CONNECT 得到 200，两端切换，客户端发送 `xy`、服务器读到 `xy`，服务器发送 `zw` | HF-F96 |
| `connect_refused` | CONNECT 得到 403，两端仍是 HTTP，切换被拒绝，不能发送新协议字节，可以发送下一个请求 | HF-F96、HF-F91 |
| `r101_ok`、`r200_ok` | 101（Connection: upgrade，Upgrade: x-early）与 CONNECT 的 200 满足 `SwitchOk` | 合法条件非空 |
| `tunnel_e` | 下游送来 `ab` 后 FIN，中介检测、转发、关闭，满足 `TSettled` | HF159、HF160 |
| `tunnel_fail_e` | 同上，但向上游发送失败，`ab` 未交付即关闭 | HF-F94 |
| `no_early_close` | 检测之后既未转发也未失败就关闭 | 不是合法的一步 |
| `no_early_fail` | 数据来源一侧还没结束、没有检测关闭时的发送失败 | 不是合法的一步（HF-F94-R1） |

## 4. 已知限制

- **下行边界的客户端一侧（HF-R6，HF-M1 必做）。** 客户端实际消费的最后一个 HTTP 响应组与服务器的切换响应组对应，下行剩余字节的边界确定。需要把 HF-III-D 的响应对应搬到 `GRun` 上；在 HF-III-H 中处理，尽量复用 HS 正在推进的响应组读取证明。
- **隧道中介没有接入代理的联合执行（HF-R7，HF-M1 必做）。** CONNECT、Upgrade 与代理两侧联合执行接通，隧道字节的来源、转发、关闭均可追溯。在 HF-III-H 的代理联合执行中处理。
- **上行结论的前提。** `up_split`、`up_cut`、`pipelined_cut`、`switch_boundary` 要求服务器日志都是请求记录（`Took`）。`refused_not_tunnel` 只排除拒绝记录本身成为切换响应；连接上先拒绝一个请求、继续读取（`E_goes`）、再在后一个请求上切换的运行，这些结论不覆盖。
- **两端对应的连接结论。** 一般的 `GRun` 上需要重新陈述（第 2.3 节）；HS 基于 `JRun` 的结论不能自动扩大到这一执行域。
- **新协议本身。** 新协议的文法、语义、它是否读取或接受交给它的字节，以及它对原请求的处理（条目 118），都由契约 `proto` 代表，没有形式化；契约本身是外部条件。
- **层次顺序。** 条目 113 的「layer-ascending order」相对于外部层次关系 `p_below` 表达，部分覆盖：层次关系本身没有定义。
- **中介自行关闭。** 两侧都打开时中介关闭（`T_drop`）不受约束；RFC 没有规定这种情形。
- **HF-R3** 按 HF-III-E 的安排放到 HF-III-H；**HF-R2、HF-R4、HF-R5** 按既定安排后移。

## 5. 对 HS、SD-II 与 IV 的作用

| 研究线 | 可以使用的入口 | 说明 |
| --- | --- | --- |
| HS | `server_switch`、`client_switch`、`server_over`、`client_over`；`GRun`、`grun_ends`、`grun_jrun`；`grun_not_jrun` | 单端结论可以从 `GRun` 投影；基于 `JRun` 的 `hs_conn_no` 等不能自动扩大到 `GRun`（`grun_not_jrun`）；`pipelined_into`、`early_read_as_http` 是切换点上协议归属不一致的模型内见证，是否构成安全问题由 HS 判定 |
| SD-II | `SwitchOk`；两条见证 | 101 与 CONNECT 2xx 的字段条件。「协议归属完整性」（双方是否把同一段字节交给同一个协议）作为待评价的语义问题登记，不加入 DCore |
| IV | `SwitchOk`、`EarlyOk`、`TStep` | 实现的 Upgrade、CONNECT 处理可以对照 `W_switch` 的条件、提前发送的资格与隧道的关闭规则 |

HS、IV 的已有文件没有构造 `W_switch` 步骤，也没有调用 `acts_run`、`trip_conn`，全部重新编译通过，没有修改。

## 6. 逐条追溯

条目编号见 [`rfc-requirements.md`](rfc-requirements.md)。

| RFC | 条目 | 等级 | 覆盖 | 位置 | 说明 |
| --- | --- | --- | --- | --- | --- |
| 9110 §7.8 | 110 | MAY | 已覆盖 | `offers_upgrade`、`AsksSwitch` | 客户端提出 Upgrade |
| 9110 §7.8 | 111 | MAY | 已覆盖 | `early_read_as_http` | 服务器忽略 Upgrade，继续 HTTP |
| 9110 §7.8 | 112 | SHOULD | 已覆盖 | `SameProto` | 协议名大小写不敏感；版本逐字节比较 |
| 9110 §7.8 | 113 | MUST | 部分覆盖 | `SwitchOk`；`Layered` | 101 带非空 Upgrade；层次升序相对外部层次关系 `p_below` |
| 9110 §7.8 | 114 | MUST NOT | 已覆盖 | `SwitchOk`（`SameProto`） | 101 的协议都是请求列出的 |
| 9110 §7.8 | 115 | MAY | 已覆盖 | `SwitchOk` 不约束偏好顺序 | 与层次顺序（113）分开 |
| 9110 §7.8 | 116、117 | MUST、MAY | 已有（此前阶段） | — | 426 与其他响应的 Upgrade，本阶段不涉及 |
| 9110 §7.8 | 118 | MUST NOT | 外部契约 | `p_honor`、`SwitchFits` | 新协议能否接受原请求的语义，由新协议决定 |
| 9110 §7.8 | 119 | MUST | 已覆盖 | `SwitchOk`（`conn_options` 含 `upgrade`） | 101 的发送方 |
| 9110 §7.8 | 120 | MUST | 已覆盖 | `SwitchOk`（`1 <= snd (req_version q)`） | HF-Q78 |
| 9110 §7.8 | 121 | MUST | 已覆盖 | `SwitchOk` 的 100 条件 | HF-Q77 |
| 9110 §7.8 | （客户端开始使用新协议） | MUST | 已覆盖 | `EarlyOk`、`pending_needs_permit`、`refused_no_early` | 完全发出请求是必要条件；提前发送另需协议许可，HF-Q76 |
| 9110 §7.8 | （协议标识语法） | — | 已覆盖 | `ProtoOk` | `protocol-name ["/" protocol-version]`，均为 token |
| 9110 §8.6 | （1xx 不带 Content-Length） | MUST NOT | 已覆盖（切换组） | `SwitchOk` 第一项 | 切换组内的临时响应与 101 |
| 9110 §9.3.6 | 187、188 | MUST | 已有（此前阶段） | 严格文法 | CONNECT 的目标与端口 |
| 9110 §9.3.6 | 189、191 | MAY、SHOULD | 范围外 | — | 部署选择 |
| 9110 §9.3.6 | 190 | MUST | 已覆盖 | `T_detect`、`T_ufail`、`T_dfail`、`T_close`、`tunnel_flushed`、`tunnel_closed`、`TSettled` | 检测、尝试、成功或失败、关闭、丢弃；HF-Q79 |
| 9110 §9.3.6 | （盲转发） | — | 已覆盖 | `tunnel_blind` | 「blind forwarding of data, in both directions」 |
| 9110 §9.3.6 | （2xx 之外不形成隧道） | — | 已覆盖 | `connect_refused` | 非 2xx 后两端仍是 HTTP |
| 9110 §9.3.6 | 192 | MUST NOT | 已覆盖 | `SwitchOk` 第一项 | CONNECT 2xx 不带 CL、TE |
| 9110 §9.3.6 | 193 | MUST | 已有 | `CTunnel` 分帧 | 客户端忽略 CL、TE |
| 9110 §15.2 | 323 | MUST NOT | 已覆盖（101） | `SwitchOk` | 不向 HTTP/1.0 发 101；其他 1xx 见 HF-III-E |
| 9110 §15.2.2 | 327 | MUST | 已覆盖 | `SwitchOk` | 101 指明切换到的协议 |
| 9112 §6.1 | 53 | MUST NOT | 已覆盖 | `SwitchOk` 第一项 | 1xx 与 CONNECT 2xx 不带 TE |
| 9112 §6.3 | （隧道分帧） | MUST | 已有 | `CTunnel`、`wrote_tunnel` | 2xx 对 CONNECT 在头部空行后立即进入隧道 |
| 9112 §2.3 | 11 | MUST | 已有（此前阶段） | — | 隧道以外的中介转发自己的版本；`tunnel_blind` 中隧道不改字节 |
| 9112 §3.2 | 24、26、32 | MUST | 已有（此前阶段） | — | CONNECT 的 authority-form |
| 9112 §9 | （无编号） | — | 已覆盖 | `server_over`、`client_over` | 切换后连接不再用于 HTTP |

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q76 | 客户端何时可以写新协议的字节 | 复审正式批准。首次评审退回后改为：完全发出请求是必要条件；切换等待中时另需协议许可 `EarlyPermitted`，Upgrade（`p_up_early`）与 CONNECT（`p_cn_early`）分开；切换成功后由实际切换的请求决定；切换被拒绝后不能再依据这次请求发送。宽松域 `loose` 与具体协议契约分开 |
| HF-Q77 | 「MUST send a 100 (Continue) response before sending a 101」 | 正式批准：同一响应组中有一条 100（`Wrote` 保证临时响应在最终响应之前） |
| HF-Q78 | 101 与 HTTP/1.0 请求 | 正式批准：HTTP/1.0 请求不得升级，不能收到 101 |
| HF-Q79 | 条目 190 的「MUST attempt to send」 | 首次评审退回，改为：检测、尝试（转发或明确的失败事件，失败只在有未转发数据时发生）、关闭两端（每个已结束的一侧，数据已转发或尝试已失败）、丢弃剩余数据；完成契约 `TSettled`。两侧先后结束不再免除转发条件。复审原则批准；按 HF-F94-R1，失败事件限制在关闭阶段、来源一侧结束之后，失败覆盖关闭时的全部待处理数据（`fail_covers`）。待定向终审 |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | `HFDuplex` 新增 `SwitchOk`、`proto_split`、`token_ok`、`ProtoOk`、`SameProto`、`protos`。`HFServerConn.SStep` 的 `W_switch` 增加最后一个前提 `(forall q, a = Took q -> SwitchOk q ws)`；`HFServerConn.acts_run` 与 `HFConn.trip_conn` 增加前提「取到的请求以切换结束时，响应组满足 `SwitchOk`」。没有修改其他已有定义 |
| 适用范围 | 服务器的切换步骤变窄，变窄的部分正好是 RFC 的 MUST、MUST NOT 所禁止的 101 与 CONNECT 2xx（第 0 节第 1 条）；不切换的运行不受影响 |
| 依赖影响 | HF：构造 `W_switch` 的只有 `acts_run` 与新文件；已有见证都不经过以切换结束的 `trip_conn`，没有修改。HS、IV：没有构造 `W_switch`、没有调用 `acts_run`、`trip_conn`；HFServerRead 的 28 个反向依赖与 IV 生命周期文件（`NgxTwoSafe`、`SafeWit`、`NgxTwoHF`、`HFWit`）全部重新编译通过。HS 基于 `JRun` 的结论在 `GRun` 上的适用范围见第 2.3 节 |
| 见证变化 | 修改前后已有见证不变；新增第 3 节各条 |
| 回归结果 | `scripts/check-hf.sh`、`scripts/check-hs.sh`、`scripts/check-iv-life.sh` 通过 |

## 9. 首次评审整改（HF-F91–F96）

| 编号 | 问题 | 整改 | 位置 |
| --- | --- | --- | --- |
| HF-F91（P0） | 提前发送的许可由必要条件直接推出；被拒绝后仍可发送；切换成功后流水线请求使客户端不能发送 | 新协议契约 `proto`，宽松域 `loose` 与具体契约分开；切换的三种状态 `SwPending`、`SwRefused`、`MSwitched`（`sw_cases`、`sw_apart`）；`EarlyOk` 改为「已切换，或等待中且 `EarlyPermitted`」，Upgrade 与 CONNECT 分开；`refused_no_early`、`pending_needs_permit`、`switched_early`；回归 `strict_no_early`（反）、`pipelined_into` 的 `EarlyOk`（正）、`connect_refused`（被拒绝） | `HFSwitch.proto`、`EarlyOk`；`HFSwitchEx` |
| HF-F92（P1） | 见证用 WebSocket，而 RFC 6455 §4.1 要求客户端等待握手响应 | 见证改用抽象协议 x-early，契约 `xp` 列出提前发送、流水线、接受原请求的条件与层次关系；WebSocket 式契约 `strict_p` 下提前发送不可达；第 0 节第 8 条按命题分层；`pipelined_into` 只陈述字节留在新协议的输入中 | `HFSwitchEx.xp`、`strict_p`；第 0、3 节 |
| HF-F93（P1） | 101 的 CL、TE 未禁止；协议名与版本未分开；层次顺序缺口 | `SwitchOk` 第一项要求组内每条响应都不带 CL、TE；`ProtoOk` 检查 `protocol-name ["/" protocol-version]` 语法，`SameProto` 协议名不区分大小写、版本逐字节比较；层次升序用外部关系 `p_below` 与 `Layered`，在切换步骤的 `SwitchFits` 中要求，标为部分覆盖；偏好顺序与层次顺序在报告中分开 | `HFDuplex.SwitchOk`、`ProtoOk`、`SameProto`；`HFSwitch.Layered`、`SwitchFits` |
| HF-F94（P1） | 关闭时把尝试等同于成功；一侧结束后没有完成义务；先后结束免除转发条件 | `TStep` 增加检测 `T_detect`、失败事件 `T_ufail`、`T_dfail`（`fail_basis`：只在有未转发数据时）、关闭 `T_close`（对每个已结束的一侧：已转发或尝试已失败，不再以另一侧打开为条件）、自行关闭 `T_drop`；剩余数据 `rest_up`、`rest_down`；完成契约 `TSettled` 与 `tunnel_settle_any`；回归 `tunnel_e`、`tunnel_fail_e`、`no_early_close` | `HFSwitch` 第 5 节 |
| HF-F95（P0） | 报告称 HF-III-C、D 与 HS-O44 的全部连接结论在 `GRun` 上成立 | 修正第 0 节第 5 条；`grun_jrun`：没有新协议字节、客户端未结束新协议发送时 `GRun` 恢复 `JRun`；`grun_not_jrun`：一般的 `GRun` 不是 `JRun`，`conn_asked` 失败；第 2.3 节列出直接继承与需要重新证明的结论；HS 的 `hs_conn_no` 等不能自动扩大（第 5 节） | `HFSwitch.grun_jrun`；`HFSwitchEx.grun_not_jrun` |
| HF-F96（P1） | 上行前提未写进结论说明；拒绝记录的推论不充分；缺少 CONNECT 与三个时刻 | 结论说明写明两个前提；修正拒绝记录的描述（第 4 节）；合成 `switch_boundary`；CONNECT 200 见证 `connect_e`、403 回归 `connect_refused`；三个时刻（第 0 节第 7 条）与 `decided_not_written` | `HFSwitch.switch_boundary`；`HFSwitchEx` |

HF-R6、HF-R7 按评审批准纳入 HF-M1 的必做事项（第 4 节）。

## 10. 复审整改（HF-F94-R1）

| 编号 | 问题 | 整改 | 位置 |
| --- | --- | --- | --- |
| HF-F94-R1（P1） | 失败标志不记录覆盖的数据：关闭之前的一次失败可以解除之后到达的数据的转发义务 | 采用方案 A：`T_ufail`（`T_dfail`）要求已检测关闭（`t_closing`）且数据来源的一侧已结束；`fail_ended`：失败时来源一侧已结束；`ended_frozen`：结束的一侧不再有新数据；`fail_covers`、`close_covers`：失败之后该侧的数据不再增加，关闭时待处理的数据都在失败时已经待处理；回归 `no_early_fail`；`TSettled` 的表述改为「完成契约要求关闭」，`tunnel_settle_any` 只说明存在满足契约的延伸 | `HFSwitch` 第 5 节；`HFSwitchEx.no_early_fail` |

HS 的交接结论（复审确认）：已在 `JRun` 执行域内证明的安全性质继续有效；扩展到 `GRun` 时，需要重新检查联合执行前提与安全性质，不能通过单端投影自动继承。`strict_no_early` 验证的是 WebSocket 式的等待约束，不是对完整 WebSocket 的形式化。
