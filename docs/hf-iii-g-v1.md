# HTTP 协议形式化 HF-III-G（HF151–HF160）：协议切换与隧道

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-f-v1.md`](hf-iii-f-v1.md) 与 HS-O44 的定义修改（[`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)）之后，对应 RFC 9110 §7.8（Upgrade）、§9.3.6（CONNECT）、§15.2.2（101）与 RFC 9112 §6.1、§6.3、§9。研究对象是一条 HTTP/1.1 连接离开 HTTP 的那一刻：谁可以切换、切换时双方的状态怎样变化、切换前后的字节归谁，以及切换之后为什么回不去；最后是 CONNECT 隧道中介的盲转发与关闭。

新增两个 Rocq 文件，修改三个已有定义的前提。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2453 -->共 2453 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFDuplex.v` | HF151 | 新增服务器切换响应组的合法条件 `SwitchOk` |
| `theories/HFServerConn.v`、`theories/HFConn.v` | HF151 | `W_switch` 要求 `SwitchOk`；`acts_run`、`trip_conn` 相应增加前提 |
| `theories/HFSwitch.v` | HF151–HF156、HF159、HF160 | 两端的切换条件与不可逆性；带新协议字节的联合执行 `GStep`；上下行字节边界；隧道中介 `TStep` |
| `theories/HFSwitchEx.v` | HF157–HF160 | 具体字节上的见证：提前发送的新协议字节被读成 HTTP；切换请求后面流水线的 GET 被读成新协议；隧道的转发与关闭 |

任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF151 | 服务器切换的合法条件与切换步骤 | `HFDuplex.SwitchOk`；`W_switch`；`server_switch`、`refused_not_tunnel`、`wrote_tunnel` |
| HF152 | 客户端切换的条件 | `client_switch`（`CSwitchedOn`） |
| HF153 | 切换后的不可逆性；带新协议字节的联合执行 | `server_over`、`server_switched`、`client_over`；`GStep`、`GRun`、`jrun_grun`、`grun_ends`、`grun_inv` |
| HF154 | 上行：服务器在已读请求之后的输入 | `up_split` |
| HF155 | 上行与下行的切换边界 | `up_cut`、`down_server` |
| HF156 | 切换请求后面还有流水线请求时的上行边界 | `pipelined_cut` |
| HF157 | 服务器不切换时提前发送的新协议字节 | `HFSwitchEx.early_read_as_http` |
| HF158 | 服务器切换时流水线请求的归属 | `HFSwitchEx.pipelined_into` |
| HF159 | 隧道中介的盲转发 | `TStep`、`TRun`、`tunnel_blind`；`HFSwitchEx.tunnel_e` |
| HF160 | 隧道的关闭；规范追溯与本报告 | `tunnel_closed`、`tunnel_flushed`；`HFSwitchEx.no_early_close`；第 5、6 节 |

## 0. 结论

1. **服务器切换的合法条件。** HF-III-C 的服务器写出 `CTunnel` 分帧的响应组（101，或对 CONNECT 的 2xx）后进入 `WSwitched`（`W_switch`）。本阶段给这一步加上 `HFDuplex.SwitchOk`：组的最后一条是 101 时，请求不是 HTTP/1.0（条目 120、323，HF-Q78），101 带非空的 Upgrade（条目 113、327），其中每个协议都是请求的 Upgrade 列出的（条目 114），Connection 带 `upgrade` 选项（条目 119），请求带 100-continue 时同组中有 100（条目 121，HF-Q77）；最后一条不是 101（即对 CONNECT 的 2xx）时，没有 Content-Length 与 Transfer-Encoding（条目 192，RFC 9112 条目 53）。由此，切换的服务器只在它取到的最后一个请求上切换，这个请求的方法和组的最后状态满足 `tunnel`，且 101 回答的请求提出过 Upgrade（`server_switch`）；拒绝记录（400、408 等）不可能以 `CTunnel` 写出（`refused_not_tunnel`）。
2. **客户端切换的条件。** 客户端进入 `MSwitched` 时，它最后读到的响应是它自己某个请求（正好是当前的归属位置 `c_owner`）的回答，方法与状态满足 `tunnel`，101 回答的请求提出过 Upgrade（`client_switch`）。客户端侧的「忽略 CL/TE」（条目 193，RFC 9112 §6.3）由已有的 `CTunnel` 分帧体现：读到头部的空行即结束。
3. **不可逆。** 服务器一旦处于 `WSwitched`、`WShut` 或 `WGone`（`WOver`），之后任何运行都不再取请求、不再写 HTTP 响应：日志、已回答数、响应组与 HTTP 输出都冻结，`WOver` 保持（`server_over`、`server_switched`）。客户端一旦处于 `MSwitched` 或 `MClosed`，之后不再发送、等待或读取 HTTP：已发请求、等待队列、读到的响应、输出都冻结（`client_over`）。这是对 HF-III-C 已有步骤的定理，不是新加的限制。
4. **新协议的字节。** HF-III-C 的联合执行只有 HTTP 字节。`GStep` 在两个方向各加一条流：客户端写出的、不是 HTTP 的字节 `g_cu`，服务器切换后写出的字节 `g_su`；线路上的字节是 HTTP 输出接新协议字节（`g_cw`、`g_sw`）。两端的 HTTP 步骤仍是原来的 `KStep`、`SStep`，所读的字节是对方线路的开头，FIN 按 HS-O44 的 `FinFrom` 对应。客户端只有在最后发送的请求提出切换（Upgrade 或 CONNECT）且该请求已完全发出时才可以写新协议字节，可以早于收到回答（RFC 9110 §7.8：「A client cannot begin using an upgraded protocol on the connection until it has completely sent the request message」，HF-Q76）；写过之后不再发新的 HTTP 请求。服务器只在 `WSwitched` 且 HTTP 输出写完之后写新协议字节。每个 HF-III-C 的 `JRun` 都是不带新协议字节的 `GRun`（`jrun_grun`），`GRun` 在两端的投影是 `KRun`、`SRun`（`grun_ends`），所以 HF-III-C、D 与 HS-O44 的全部连接结论在 `GRun` 上成立。
5. **字节边界（上行）。** 服务器日志都是请求记录、读到的请求不多于客户端发出的请求时，服务器尚未消费的输入是「客户端后面那些请求的文本，接新协议字节」的开头（`up_split`）。服务器读完了客户端发出的全部请求时，它剩下的输入就是新协议字节的开头（`up_cut`）：切换时交给新协议的正是客户端为新协议写的字节。
6. **字节边界（下行）。** 服务器一旦写了新协议字节，它已经切换（`SwitchedOn`），HTTP 输出写完，线路上的字节是「它全部响应组的文本（`HFMulti.Replies`），接新协议字节」（`down_server`）。客户端在哪里切开这条流（它读到的响应组正是服务器写的那些、切换点之后的就是 `g_su`）需要 HF-III-D 的响应对应搬到 `GRun` 上，本阶段没有证明，登记为 HF-R6（第 4 节）。
7. **字节不归原主的两种情形（见证）。** 两者都是合规两端的运行，不是 RFC 之外的行为：
   - **切换请求后面的流水线请求被读成新协议。** 客户端在 Upgrade 请求后面流水线发送一个 GET；服务器在 Upgrade 请求上切换，GET 的完整文本留在服务器的输入中、交给新协议（`pipelined_cut`、`pipelined_into`）。客户端读到 101 后也切换，它的 GET 仍在等待队列中，不会再有 HTTP 回答（`client_over`）。
   - **提前发送的新协议字节被读成 HTTP。** 客户端发出 Upgrade 请求后、收到回答前就写新协议字节（HF-Q76 允许）；这些字节正好是一个 GET 的文本。服务器选择不切换（条目 111 允许忽略 Upgrade），把它们作为第二个 HTTP 请求取走（`early_read_as_http`）。
   
   两条见证说明，在切换点上，「发送方认为这些字节属于哪个协议」与「接收方把它们交给哪个协议」可以不同，而双方都没有违反 RFC。这是给安全专家的线索，不是走私结论。
8. **隧道中介。** 隧道建立后，中介「restrict its behavior to blind forwarding of data, in both directions」。`TStep` 描述一个中介的两侧：从下游收到的、向上游发出的、从上游收到的、向下游发出的字节，两侧各自的结束，以及中介的关闭。每个方向上中介发出的字节都是它从另一侧收到的字节的开头，不改不增、不乱序（`tunnel_blind`）。关闭后中介不再转发（`tunnel_closed`）。条目 190 的 MUST：一侧正常关闭（FIN）而另一侧仍在时，中介关闭之前已把这一侧来的全部数据发给另一侧（`tunnel_flushed`）；在还没转发完时关闭不是合法的一步（`no_early_close`）。另一侧也已结束时「尝试发送」可能失败，不加约束；中介因其他原因（例如超时）关闭也不受限。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点

| 已有定义 | 阶段 | 本阶段的用法 |
| --- | --- | --- |
| `RSer.tunnel`、`CTunnel` 分帧，`HFAssoc.Replied`、`HFMulti.Wrote` | HF-III-A、HF-III-D | 101 与 CONNECT 2xx 的分帧；`wrote_tunnel` |
| `HFDuplex.offers_upgrade`、`Told` | HF-III-A | Upgrade 请求的判定；`SwitchOk` 放在 `Told` 之后 |
| `HFServerConn.SStep` 的 `W_switch`、`WSwitched`，`HFClientConn.KStep` 的 `MSwitched` | HF-III-C | 两端的切换步骤；本阶段只给 `W_switch` 加 `SwitchOk` |
| `HFConn.JRun`、`FinFrom`、`WriteEnded`、`SendEnded` | HF-III-C、HS-O44 | `GStep` 的两端步骤与 FIN 对应 |
| `HFSeq.Sequence`、`Texts` | HF-III-C | 上行边界 `seq_cut` |
| `HFMulti.Replies`、`si_said` | HF-III-D | 下行边界 `down_server` |
| `HFServerRead.ending` | HF-III-A | 隧道两侧的结束 |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 切换的服务器写出的响应组满足 `SwitchOk`，用 `CTunnel` 分帧，且回答的是它取到的最后一个请求（`server_switch`）；每条响应都有严格文法下的文本（HF-III-C 的 `Replied`）。
- 切换的客户端读到的是它自己请求的回答（`client_switch`）。
- 隧道中介发出的字节是另一侧字节的开头（`tunnel_blind`）。

### 2.2 充分性：规约允许的行为是否都能产生？

- 不切换（条目 111）、提前发送新协议字节（HF-Q76）、切换请求后流水线发送（`pipelined_into`）、切换并写新协议字节都在 `GRun` 中可达；HF-III-C 的全部联合执行都在其中（`jrun_grun`）。
- `SwitchOk` 的每一项都来自一条 MUST 或 MUST NOT，没有加 RFC 之外的条件；101 可以选择请求中任意子集的协议、不按偏好顺序（条目 115）。已有见证全部在新前提下重新编译通过，没有一条需要修改（第 8 节）。
- 隧道中介可以在任意时刻转发任意长度的已收字节，可以在任何时候关闭（除条目 190 限制的情形），两侧可以以 FIN 或丢失结束（`tunnel_e`）。

### 2.3 可组合性：结论能否在更大的执行中使用？

1. `GRun` 投影出 HF-III-C 的 `KRun`、`SRun`（`grun_ends`），HF-III-C、D 与 HS-O44 在两端的结论直接可用。
2. 合规前提的继承：两端的 HTTP 步骤原样是 `KStep`、`SStep`，因此 HF-III-C 的全部步骤前提（包括 HS-O44 的 FIN 对应 `FinFrom`）在 `GStep` 中继承。新增的两条流各有自己的条件：客户端的 `g_cu` 用 `EarlyOk` 代替 HTTP 的发送条件（角色差异：新协议的字节不受 HTTP 文法约束，替代条件是 §7.8 的「请求完全发出」与「请求提出切换」）；服务器的 `g_su` 只在 `WSwitched` 且 HTTP 输出写完后（替代条件是 §7.8、§9.3.6 的「切换之后」）。新协议本身的文法与语义不在 HTTP 的范围内，不表达。
3. 隧道中介 `TStep` 是独立的两侧模型，没有与 HF-III-F 的代理联合执行 `PStep` 或 `GStep` 组合：代理接受 CONNECT 并建立隧道的那一步（下游 `GStep` 的服务器切换、上游的 TCP 连接）没有表示，登记为 HF-R7（第 4 节）。

## 3. 模型内见证

| 见证 | 运行 | 说明 |
| --- | --- | --- |
| `HFSwitchEx.early_read_as_http` | 客户端发出 Upgrade: websocket 的 GET，随即写新协议字节（恰为 `GET /` 的文本）；服务器取走两个 HTTP 请求，没有切换 | HF157；服务器忽略 Upgrade 是允许的 |
| `HFSwitchEx.pipelined_into` | 客户端在 Upgrade 请求后流水线发送 GET；服务器写出 101 后切换，GET 的文本留在输入中；客户端读到 101 后切换，GET 仍在等待 | HF158；`SwitchedOn` 与 `CSwitchedOn` 都成立 |
| `HFSwitchEx.r101_ok` | 101 带 Connection: upgrade 与 Upgrade: websocket，满足 `SwitchOk` | 合法条件非空 |
| `HFSwitchEx.tunnel_e` | 下游送来 `ab` 后 FIN，中介转发 `ab`，关闭 | HF159、HF160 |
| `HFSwitchEx.no_early_close` | 同一状态下未转发就关闭 | 不是合法的一步 |

## 4. 已知限制

- **下行边界的客户端一侧（HF-R6）。** `down_server` 给出服务器一侧的线路组成；客户端读到的响应组就是服务器写的那些、切换点之后的就是 `g_su`，需要把 HF-III-D 的 `conn_responses` 与区间结论搬到 `GRun` 上。本阶段没有证明，登记为 HF-R6，在 HF-III-H 中与多请求连接一并处理，最迟 HF-III-FINAL。
- **隧道中介没有接入代理的联合执行（HF-R7）。** `TStep` 是一个中介两侧的独立模型；代理对 CONNECT 的接受（RFC 9110 §9.3.6 的 2xx 由代理给出）、上游 TCP 连接的建立、以及代理转发 Upgrade 请求后在两条连接上同时切换，都没有表示。HF-III-H 的「代理联合执行」处理，最迟 HF-III-FINAL。
- **上行结论的前提。** `up_split`、`up_cut`、`pipelined_cut` 要求服务器日志都是请求记录（`Took`）；有拒绝记录时服务器不会切换（`refused_not_tunnel`），连接级 408 之后也不会（HS-O44 的 `idled_no_tunnel`），所以这个前提只排除不切换的运行。
- **新协议本身。** 新协议的文法、语义与它对已收 HTTP 请求的处理（条目 118「the received message semantics can be honored by the new protocol」）在范围之外。
- **CONNECT 请求之后的数据。** RFC 9110 §9.3.6 说 CONNECT 请求头部之后的数据的解释由 HTTP 版本决定；HF-Q76 对 HTTP/1.1 一律按「请求完全发出后可以写」处理，Upgrade 与 CONNECT 相同。
- **HF-R3** 按 HF-III-E 的安排放到 HF-III-H；**HF-R2、HF-R4、HF-R5** 按既定安排后移。

## 5. 对 HS、SD-II 与 IV 的作用

| 研究线 | 可以使用的入口 | 说明 |
| --- | --- | --- |
| HS | `server_switch`、`client_switch`、`server_over`、`client_over`；`GRun` 与 `grun_ends` | HS 的切换相关结论可以从 `GRun` 投影；`pipelined_into`、`early_read_as_http` 是切换点上字节归属不一致的模型内见证，是否构成 HS 意义上的安全问题由 HS 判定 |
| SD-II | `SwitchOk` | 101 与 CONNECT 2xx 的字段条件 |
| IV | `SwitchOk`、`TStep` | 实现的 Upgrade、CONNECT 处理可以对照 `W_switch` 的条件与隧道的关闭规则 |

HS、IV 的已有文件没有构造 `W_switch` 步骤，也没有调用 `acts_run`、`trip_conn`，全部重新编译通过，没有修改。

## 6. 逐条追溯

条目编号见 [`rfc-requirements.md`](rfc-requirements.md)。

| RFC | 条目 | 等级 | 覆盖 | 位置 | 说明 |
| --- | --- | --- | --- | --- | --- |
| 9110 §7.8 | 110 | MAY | 已覆盖 | `offers_upgrade`、`AsksSwitch`、`pipelined_into` | 客户端提出 Upgrade |
| 9110 §7.8 | 111 | MAY | 已覆盖 | `early_read_as_http` | 服务器忽略 Upgrade，继续 HTTP |
| 9110 §7.8 | 112 | SHOULD | 已覆盖 | `SwitchOk` 用 `elems_lower` | 协议名大小写不敏感 |
| 9110 §7.8 | 113 | MUST | 已覆盖 | `SwitchOk` 第一项 | 101 带非空 Upgrade；基线表中「层次顺序」部分没有表达（多个协议的层次） |
| 9110 §7.8 | 114 | MUST NOT | 已覆盖 | `SwitchOk` | 101 的协议都是请求列出的 |
| 9110 §7.8 | 115 | MAY | 已覆盖 | `SwitchOk` 不约束顺序 | |
| 9110 §7.8 | 116、117 | MUST、MAY | 已有（此前阶段） | — | 426 与其他响应的 Upgrade，本阶段不涉及 |
| 9110 §7.8 | 118 | MUST NOT | 范围外 | 第 4 节 | 新协议的语义 |
| 9110 §7.8 | 119 | MUST | 已覆盖 | `SwitchOk`（`conn_options` 含 `upgrade`） | 101 的发送方 |
| 9110 §7.8 | 120 | MUST | 已覆盖 | `SwitchOk`（`1 <= snd (req_version q)`） | HTTP/1.0 的 Upgrade 被忽略，HF-Q78 |
| 9110 §7.8 | 121 | MUST | 已覆盖 | `SwitchOk` 的 100 条件 | HF-Q77 |
| 9110 §7.8 | （客户端提前发送） | — | 已覆盖 | `EarlyOk`、`G_cu` | 「cannot begin … until it has completely sent the request」，HF-Q76 |
| 9110 §9.3.6 | 187、188 | MUST | 已有（此前阶段） | 严格文法 | CONNECT 的目标与端口 |
| 9110 §9.3.6 | 189、191 | MAY、SHOULD | 范围外 | — | 部署选择 |
| 9110 §9.3.6 | 190 | MUST | 已覆盖 | `T_close`、`tunnel_flushed`、`no_early_close` | 一侧 FIN 另一侧仍在时先转发完；HF-Q79 |
| 9110 §9.3.6 | （盲转发） | — | 已覆盖 | `tunnel_blind` | 「blind forwarding of data, in both directions」 |
| 9110 §9.3.6 | 192 | MUST NOT | 已覆盖 | `SwitchOk` 第二项 | CONNECT 2xx 不带 CL、TE |
| 9110 §9.3.6 | 193 | MUST | 已有 | `CTunnel` 分帧 | 客户端忽略 CL、TE |
| 9110 §15.2 | 323 | MUST NOT | 已覆盖（101） | `SwitchOk` | 不向 HTTP/1.0 发 101；其他 1xx 见 HF-III-E |
| 9110 §15.2.2 | 327 | MUST | 已覆盖 | `SwitchOk` | 101 指明切换到的协议 |
| 9112 §6.1 | 53 | MUST NOT | 已覆盖 | `SwitchOk` 第二项 | 同 192 的 TE 部分 |
| 9112 §6.3 | （隧道分帧） | MUST | 已有 | `CTunnel`、`wrote_tunnel` | 2xx 对 CONNECT 在头部空行后立即进入隧道 |
| 9112 §2.3 | 11 | MUST | 已有（此前阶段） | — | 隧道以外的中介转发自己的版本；`tunnel_blind` 中隧道不改字节，不受此约束 |
| 9112 §3.2 | 24、26、32 | MUST | 已有（此前阶段） | — | CONNECT 的 authority-form |
| 9112 §9 | （无编号） | — | 已覆盖 | `server_over`、`client_over` | 切换后连接不再用于 HTTP |

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q76 | 客户端何时可以写新协议的字节 | 最后发送的请求提出 Upgrade 或是 CONNECT、且已完全发出之后，可以早于收到回答；写过之后不再发 HTTP 请求。服务器不切换时这些字节被当作 HTTP 读取（`early_read_as_http`），这是 RFC 允许的结果。待评审 |
| HF-Q77 | 「MUST send a 100 (Continue) response before sending a 101」 | 读成：同一响应组（101 之前的临时响应）中有一条 100。待评审 |
| HF-Q78 | 101 与 HTTP/1.0 请求 | 不允许：条目 120 要求服务器忽略 HTTP/1.0 请求的 Upgrade，条目 323 禁止向 HTTP/1.0 客户端发 1xx。待评审 |
| HF-Q79 | 条目 190 的「MUST attempt to send」 | 一侧正常关闭（FIN）而另一侧仍打开时，关闭前已转发完这一侧的全部数据；另一侧也已结束或这一侧是丢失时不约束；中介因其他原因关闭不受限。待评审 |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | `HFDuplex` 新增 `SwitchOk`。`HFServerConn.SStep` 的 `W_switch` 增加最后一个前提 `(forall q, a = Took q -> SwitchOk q ws)`；`HFServerConn.acts_run` 与 `HFConn.trip_conn` 增加前提「取到的请求以切换结束时，响应组满足 `SwitchOk`」。没有修改其他已有定义 |
| 适用范围 | 服务器的切换步骤变窄，变窄的部分正好是 RFC 的 MUST、MUST NOT 所禁止的 101 与 CONNECT 2xx（第 0 节第 1 条）；不切换的运行不受影响 |
| 依赖影响 | HF：构造 `W_switch` 的只有 `acts_run` 与新文件；已有见证都不经过以切换结束的 `trip_conn`，没有修改。HS、IV：没有构造 `W_switch`、没有调用 `acts_run`、`trip_conn`；HFServerRead 的 28 个反向依赖与 IV 生命周期文件（`NgxTwoSafe`、`SafeWit`、`NgxTwoHF`、`HFWit`）全部重新编译通过 |
| 见证变化 | 修改前后已有见证不变；新增第 3 节的五条 |
| 回归结果 | `scripts/check-hf.sh`、`scripts/check-hs.sh`、`scripts/check-iv-life.sh` 通过 |
