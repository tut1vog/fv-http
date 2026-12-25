# HTTP 协议形式化 HF-III-F（HF141–HF150）：代理与中间组件的执行语义

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-e-v1.md`](hf-iii-e-v1.md) 之后，对应 RFC 9110 §7.6、§7.7、§10.1.1（代理部分）、§15.2、§15.5.8 与 RFC 9112 §9.3、§9.6。研究对象是一个代理在两条独立连接上的协议行为：下游它是服务器，上游它是客户端，中间是合法改写、正文的流式转发、自己给出的响应和两条连接各自的结束。

新增两个 Rocq 文件，共 125 条结论（按首次评审 HF-F83–F87 与复审 HF-F83-R1、F84-R1 整改，见第 9、10 节）。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2368 -->共 2368 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFProxyRun.v` | HF141–HF150 | 代理的联合执行 `PStep`：两条连接各是一次 HF-III-E 交换（`HFExpect.XStep`），代理的上游写入、转发、丢弃、本地响应与下游服务；运行不变式 `PInv`、`PDuty`；代理的 Expect 义务 `ProxyMet`；完成契约 `PSettled`；入口 `CompliantPRun` |
| `theories/HFProxyRunEx.v` | HF142–HF150 | 具体字节上的流式转发、转发 200、上下游各自结束；带 100-continue 的请求：只凭头部的本地 407、转发上游的 100、本地 100 之后转发上游 200 |

HF150 是本报告与入口文档。任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF141 | 盘点已有代理语义与连接模型 | 第 1 节 |
| HF142 | 下游接收与上游发送两条独立连接 | `pst`（`dn`、`up`）；`proxy_runs` |
| HF143 | 请求目标、字段与逐跳字段的合法改写 | `CompliantPRun` 中的 `FwdReq`；`proxy_request`；`fwd_e` |
| HF144 | 请求正文的增量接收与转发 | `Causal`、`causal_kept`、`carried_whole`、`sent_all_received`；`stream_up` |
| HF145 | 响应方向的读取、改写与转发 | `P_forward`、`P_drop`；`given_source`、`proxy_fwd_mix`、`proxy_fwd_all`、`handled_kept`；`fwd_all_e`、`mixed_e` |
| HF146 | Expect 转发与代理自行生成 100 | `ProxyMet`、`proxy_due_met`、`local_head_basis`、`forwarded_head`、`continue_source`；`forward_continue_e`、`local_100_open`、`mixed_e` |
| HF147 | 代理自行生成最终响应，包括 407 | `P_local`、`LocalOk`、`local_407`、`local_407_auth`；`local_refusal_e` |
| HF148 | 上下游连接的独立关闭、排空与复用 | `down_next`、`up_next`、`psettle_any`；`independent_e` |
| HF149 | 完整代理交换与已有代理语义的组合 | `proxy_fwd_mix`（HF-I-D 的 `FwdAll`）、`proxy_request`（`FwdReq`）、`proxy_runs`（HF-III-E 全部结论）、`compliant_down`、`compliant_up`（两侧的合规执行）|
| HF150 | 非空联合执行见证、规范追溯及接口检查 | `compliant_e`、`settled_e`、`local_refusal_e`；第 3、5、6 节 |

## 0. 结论

1. **两条连接，一个代理。** 联合状态 `pst` 有下游连接 `dn`（客户端与作为服务器的代理）和上游连接 `up`（作为客户端的代理与下一个服务器），各是 HF-III-E 的 `xst`。客户端、下一个服务器和网络的动作就是 HF-III-E 的步骤（`P_client`、`P_origin`）；代理的动作也是 HF-III-E 的步骤，再加上把两条连接联系起来的条件（`P_up`、`P_serve`、`P_forward`、`P_drop`、`P_local`）。每次联合运行在两条连接上的投影都是 HF-III-E 的运行（`proxy_runs`），所以 HF-III-E 的所有结论分别对两条连接成立：事件先后、读出即决定、`next_kept` 等。下游的代理是「转发的服务器」（`HFExpect.x_relay`）：它转发的最终响应由下一个服务器决定，不受源服务器「仅凭头部决定」的限制；它自己的义务写在 `PStep` 中（结论 5、6）。
2. **合法改写。** 代理上游发送的请求由计划 `p2` 给出，入口 `CompliantPRun` 要求它与下游收到的请求由 HF-I-D 的 `FwdReq` 联系：目标、Host、逐跳字段、Via、Max-Forwards、Proxy-Authorization 都按已有关系改写。上游写完的字节就是这个请求的文本（`proxy_request`）。
3. **流式转发请求正文。** 代理只有在下游头部到齐之后才向上游写，且不转换内容时，它向上游发出的内容永远是它从下游收到的内容的开头（`Causal`、`causal_kept`）。内容按接收方能够知道的程度计算（`carried`：头部之后的字节，chunked 时用 HF-III-B 的 `decoded`），所以上下游分帧可以不同。代理不必等下游请求收完才开始上游发送：`stream_up` 中，上游已经写出头部和第一个正文字节时，客户端还没有发完请求。反过来，代理写完上游请求时，它一定已经收到了全部内容（`sent_all_received`，用 `carried_whole`）。
4. **转发响应。** 代理转发它从上游读到的响应，一条一条按顺序，每条按 `FwdResp` 改写（`P_forward`）；只有 HTTP/1.0 客户端的 1xx 和代理自己要求的 100 可以丢弃（`P_drop`，RFC 9110 §15.2）。客户端得到的每条响应要么是转发的，要么是代理自己的（`given_source`）。上游交换结束、每条响应都处理过时，转发的那些响应正好是 HF-I-D 的 `FwdAll` 允许代理由上游响应做出的那一组，其余的是代理自己的、各自满足 `LocalOk`（`proxy_fwd_mix`，允许本地响应与转发响应混合；没有本地响应时即 `proxy_fwd_all`）。代理给出自己的最终响应之前，必须先转发或合法丢弃已经读到而未处理的上游临时响应（`P_local` 的条件）；因此一旦下游有了最终响应，在那之前读到的每条上游临时响应都已处理，之后关闭连接也不解除（`handled_kept`，用记录两个事件先后的 `seen`）。
5. **代理自己的响应。** 代理可以自己回答（`P_local`），条件是 `LocalOk`：符合配置；100 只在代理认为下一个服务器只支持 HTTP/1.0 时给出（RFC 9110 §10.1.1 条目 215）；4xx、5xx 满足 HF-I-C 的 `ErrorOk`；407 满足 HF-II-B 的 `HFAccess.Challenged`（在代理处）。因此代理自己的 407 带有一个适用于该代理和当前请求的认证挑战，且只在凭据缺失或无效时给出（`local_407_auth`，用 `HFAccess.challenge_applies`；字段非空的 `local_407` 是它的较弱推论）。客户端得到的 100 要么来自上游，要么代理认为下一个服务器只支持 HTTP/1.0（`continue_source`）。
6. **代理的 Expect 义务。** RFC 9110 §10.1.1 对代理的要求与源服务器不同：收到 100-continue 的头部后，代理要么立即给出仅凭头部即可确定的最终响应，要么向下一跳转发请求行和头部。触发条件是 `ProxyDue`：已收到完整头部、请求含 100-continue 且有内容随后（HF-F83-R1）；与源服务器的 `Due` 不同，它不要求头部单独到达，内容随头部提前到达不免除代理的义务（`proxy_due_any`、`early_body_e`）。义务本身写成 `ProxyMet`：已转发头部（`HeadSent`），或者有一条代理自己的、仅凭头部决定的最终响应。「立即」部分覆盖：欠回答而尚未转发头部时，代理自己的最终响应只能依据头部（`P_local` 的条件，`local_head_basis`）；这只约束决定的依据，不约束决定的时机，仅凭头部能够决定不推出已经及时决定，等待的限制没有表达。代理自己的 100 不解除这项义务：`local_100_open` 中客户端已经得到 100（源服务器意义上的 `Answered` 成立），但代理既没有转发头部也没有最终响应，`ProxyMet` 不成立。头部单独到达时，下游交换满足 `Settled` 即推出代理已满足 `ProxyMet` 或已关闭下游（`proxy_due_met`）；一般情形由 `PSettled` 在 `ProxyDue` 上要求（转发来的响应意味着头部已转发，`forwarded_head`）。三类具体运行：只凭头部的本地 407（`local_refusal_e`）、转发头部并转发上游的 100（`forward_continue_e`）、本地 100 之后转发请求与上游的 200（`mixed_e`）。
7. **两条连接各自结束。** 代理在下游继续下一个请求时，请求必须允许代理保持连接（HF-III-C 的 `ReqPersists true`），因此客户端一定不是 HTTP/1.0（RFC 9112 §9.3 条目 102），并且已经读完请求、写完响应（`down_next`）；上游由下一个服务器按 HF-III-E 的条件决定（`up_next`）。两边的关闭互不影响：`independent_e` 中上游两端都已关闭，下游仍然打开并准备下一个请求。
8. **完成契约。** `PSettled` 要求两条连接各自满足 HF-III-E 的 `Settled`（上游从未使用时除外；使用后关闭的上游仍按 `Settled`）；代理欠回答（`ProxyDue`）时由它自己的义务 `ProxyMet` 满足，或者下游已关闭（源服务器的 `Answered` 不够）；下游一旦给出最终响应，在那之前读到的上游临时响应都已处理（`Handled`），之后计划关闭也不解除，只有在最终响应之前中断的交换免除这一项。任何运行都能延伸到满足契约的状态（`psettle_any`）；`settled_e` 是下游不关闭而满足契约的运行，`local_refusal_e` 与 `mixed_e` 是给出最终响应后关闭的运行。
9. **合规入口。** `CompliantPRun` 继承两侧的合规条件（HF-F84）：下游是 HF-III-E 的 `ClientReq` 与 `WaitOk`，代理是转发的服务器；上游一旦使用，代理发送的请求是计划、由 `FwdReq` 联系下游请求（代替 `ClientReq`：代理转发收到的请求，而不是自己组成请求），等待配置满足 `WaitOk`，代理以 `RoleProxy` 读取响应，级别与下游相同；下一个服务器是源服务器（`x_relay = false`，HF-F84-R1），所以它的最终响应满足源服务器的决定依据（`upstream_basis`；HF-III-E 相应增加 `CompliantOriginRun` 与 `origin_basis`）。多级代理将来由多个联合执行组合，不由放开上游角色得到。合规联合执行投影出下游的 `CompliantXRun`（`compliant_down`）与上游的合规执行（`compliant_up`）。从未使用上游的本地拒绝不要求存在转发请求（`local_refusal_e` 通过入口）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点（HF141）

| 已有定义 | 阶段 | 本阶段的用法 |
| --- | --- | --- |
| `HFProxy.FwdReq`、`FwdResp`、`FwdAll`、`proxy_asked`、`relay_req`、`relay_resp` | HF-I-D | 改写关系原样复用；`FwdAll` 是 `proxy_fwd_all` 的结论 |
| `HFRelay.Relay`、`HFTrip.CheckedRelay`、`HFRouted` | HF-I-D、HF-II-A | 整条报文的一次往返；本阶段把它展开到两条连接的时间上 |
| `HFRequestFields.HeadAct` 的 `HA_forward`、`old` | HF-II-D | 代理收到头部后的选择；`old` 对应 `p_old` |
| `HFStatus.ErrorOk`、`Holds`（407 要求 `KProxy`） | HF-I-C | 代理自己的错误响应 |
| `HFPersist.ReqPersists`、`proxy_10_closes` | HF-III-C | 下游继续使用连接的条件 |
| `HFDecode.decoded`、`decoded_iff`、`decodes_bound` | HF-III-B | 正文因果的计量 |
| `HFExpect.XStep`、`Settled`、`next_kept`、`CompliantXRun` | HF-III-E | 两条连接各自的执行；下游入口 |
| `HFAccess.Challenged`、`at_proxy`、`challenge_applies`、`gd_fits` | HF-II-B | 代理自己的 407 的认证挑战 |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 上游写完的字节是 `FwdReq` 允许的请求的文本（`proxy_request`），下游写出的每条响应都有严格文法下的文本（HF-III-E 的 `XStep`）。
- 客户端得到的响应是 `FwdResp` 允许的改写或代理自己的、满足 `LocalOk` 的响应（`given_source`）；完整时转发的部分是 `FwdAll`（`proxy_fwd_mix`）。
- 代理自己的 407 带有适用于该代理与请求的挑战（`local_407_auth`）；欠回答时代理自己的最终响应只依据头部（`local_head_basis`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 下游请求未收完就开始上游发送 | `P_up` 只要求头部到齐与内容因果；`stream_up` |
| 改写分帧（例如 Content-Length 与 chunked 互换） | `Causal` 按内容而不是字节比较 |
| 转换内容的代理 | `px_transforms = true` 时不加内容因果条件（其内容对应是转换的契约，见第 4 节） |
| 转发或丢弃 1xx | `P_forward`、`P_drop` |
| 代理转发头部、让下一个服务器回答 100 | `P_up`、`P_forward`；`forward_continue_e` |
| 代理认为下一个服务器只支持 HTTP/1.0 时自行给 100 | `P_local`；`local_100_open`、`mixed_e` |
| 代理只凭头部拒绝（407、417、502 等） | `P_local`；`local_refusal_e` |
| 本地响应与转发响应在同一条下游连接上 | `proxy_fwd_mix`；`mixed_e` |
| 转发头部之后，代理按上游的结果给出最终响应，不受「仅凭头部」限制 | `x_relay`；`P_forward` |
| 上游关闭后下游继续，或反之 | 两条连接的步骤互不约束；`independent_e` |
| 代理在下游保持连接、在上游关闭 | `down_next`、`independent_e` |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- `compliant_e`：一次具体运行同时满足加强后的入口 `CompliantPRun`（下游的 `ClientReq`、`WaitOk`，上游的 `PlanOk`、`FwdReq`、`WaitOk`、`RoleProxy`），并且 `settled_e` 满足完成契约；`local_refusal_e` 在等待 100 的客户端与从未使用的上游下同样通过入口和契约。
- 入口投影出两侧各自适用的合规执行：`compliant_down`（HF-III-E 的 `CompliantXRun`）、`compliant_up`。
- 组合时逐项检查了上一层的合规前提（HF-F84 的工程要求）：`ClientReq` 只适用于下游客户端，上游由 `FwdReq` 代替；`WaitOk` 两侧都适用；源服务器的 `x_by` 与「仅凭头部」只适用于代理自己的响应，转发的响应不受（`x_relay`）；源服务器的 `Answered` 不是代理的 Expect 义务，代之以 `ProxyMet`；`Settled` 对两条连接都适用，代理另加 `ProxyMet` 与 `Handled`。
- 两条连接都是 HF-III-E 的运行（`proxy_runs`），转发关系是 HF-I-D 的 `FwdReq`、`FwdResp`、`FwdAll`，持久连接是 HF-III-C 的 `ReqPersists`，错误响应是 HF-I-C 的 `ErrorOk`。

## 3. 模型内回归

| 回归 | 说明 |
| --- | --- |
| `plan1`、`plan2`、`fwd_e` | 客户端的 `POST http://a/`（Content-Length: 2）与代理转发的 `POST /`（加 Via）都满足 `PlanOk`，两者满足 `FwdReq`（由 `relay_req` 计算） |
| `stream_up` | 上游写出头部和第一个正文字节时，客户端尚未发完 |
| `proxy_run_e` | 22 步的完整运行：头部、正文分两次经过代理，下一个服务器回 200，代理转发（加 Via），客户端读取，代理在下游准备下一个请求，上游两端关闭 |
| `independent_e` | 上游结束、下游保持 |
| `fwd_all_e` | 客户端得到的就是 `FwdAll` 由 200 做出的响应 |
| `compliant_e`、`settled_e` | 运行满足加强后的入口与完成契约 |
| `plane1`、`plane2`、`fwd_ee` | 带 `Expect: 100-continue` 的请求及其转发（加 Via），客户端等待 100 |
| `local_refusal_e` | 直接最终拒绝：欠回答时代理只凭头部回 407（挑战 `Basic`，`Challenged` 在代理处成立），客户端没有发送正文，双方关闭，上游从未使用；`ProxyMet` 成立，满足入口与完成契约 |
| `forward_continue_e` | 正常转发：代理转发头部，下一个服务器回 100，代理转发（加 Via）；`ProxyMet` 由已转发的头部满足，客户端得到的 100 来自上游 |
| `local_100_open` | 本地 100：代理认为下一个服务器只支持 HTTP/1.0，自己回 100；`Answered` 成立而 `ProxyMet` 不成立 |
| `mixed_e` | 接着上一条：代理转发请求，下一个服务器回 200，代理转发；下游是本地 100 与转发的 200，`FwdAll` 对转发部分成立，双方关闭后满足完成契约 |

## 4. 已知限制

- **响应不流式转发（HF-R5）。** 代理读完一条上游响应才决定转发的响应，响应内容没有边收边发。请求方向已经流式。响应方向的流式需要在 `XStep` 中加入部分读取，登记为 HF-R5，与 HF-R4 一起在 HF-III-H 处理。
- **一条连接一次交换。** 复用只表示到「准备下一个请求」（`s_next`）为止，没有在同一条连接上接着执行下一次交换；连接池、上游连接的选择与多个下游共享上游连接都没有表示（实现自由）。连接级嵌入仍是 HF-R4。
- **一个代理，没有隧道。** CONNECT、101 之后的协议归 HF-III-G；代理链由 HF-I-D 的 `Hops` 描述，没有展开成多条连接的执行。
- **代理的 Expect 义务（条目 214）部分覆盖。** 触发条件（`ProxyDue`）与本地最终响应的依据（只依据头部）已经表达；「立即」的等待限制没有表达：仅凭头部能够决定某个响应，不推出已经及时决定，代理在转发头部之前可以先等待其他事件。本轮不加物理时间模型。
- **转换内容的代理（HF-F87）。** `Causal` 的内容前缀条件只约束不转换内容的代理（`px_transforms = false`）。HF-I-D 的 `fq_body` 也只在不转换时要求上游内容等于下游内容，转换时自动成立。因此转换代理的内容对应与流式因果性都没有形式化，登记为外部转换契约：本阶段对它只约束头部到齐之后才向上游写。内容前缀的结论只针对已经能够解码的内容开头，不推广到完整消息、尾部字段与任意转换。`Causal` 是写上游的步骤 `P_up` 的前提；`causal_kept` 是它在之后每个状态都成立的保持定理。
- **决定依据。** `x_by` 与 `p_local` 是外部给出的决定关系，本阶段只约束它们出现的时机与依据的字节，不约束它们的内容。
- **本地的非错误响应**（例如缓存命中）只受配置 `p_local` 约束，缓存语义不在本阶段。
- **HF-R2、HF-R3、HF-R4** 按既定安排后移（见 [`hf-iii-e-v1.md`](hf-iii-e-v1.md) 第 4 节）。

## 5. 对 HS、SD-II 与 IV 的作用

- **SD-II**：代理上游发出的请求文本由 `FwdReq` 与内容因果共同约束，分帧可以不同而内容一致。安全专家可以关注的线索是：代理在下游请求未收完时已经开始上游发送（`stream_up`），上游服务器对请求边界的判断完全依赖代理选择的分帧；`Causal` 只保证不转换内容的代理不发出未收到的内容，不保证两侧对边界的理解一致，那是 HF-I-D `FwdReq` 的 `fq_length` 与 HF-III-A 的 `ReqOctets` 的任务。
- **HS**：代理作为下游服务器时，HF-III-E 的 `next_kept` 之外还要求 `ReqPersists true`（`down_next`）；HS 若描述代理，应使用这个条件，而不是源服务器的 `ReqPersists false`。HS 直接引用联合执行时应从 `CompliantPRun` 出发，用 `compliant_down`、`compliant_up` 取得两侧的合规执行；代理的 Expect 判断用 `ProxyMet`，不是 `Answered`。
- **线索**：一个把本地 100 当作 Expect 义务已经完成、从而迟迟不转发头部的代理，正是 `local_100_open` 描述的状态；一个给出本地错误后仍保留上游连接的代理，之后读到的上游响应不再转发，`Handled` 只覆盖在本地最终响应之前读到的那些。
- **IV**：实现的代理可以对照 `P_forward`、`P_drop`：丢弃了不该丢弃的 1xx（不是 HTTP/1.0 客户端，也不是自己要求的 100），或者在下游对 HTTP/1.0 客户端保持连接，都违反本阶段的关系。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中的编号（RFC 9110 与 RFC 9112 分别编号）。只列本阶段改变状态或新增执行意义的条目；改写本身的条目（RFC 9110 §7.6.1–§7.7）已在 HF-I-D、HF-II-A 覆盖，本阶段通过 `FwdReq`、`FwdResp` 继承。

| RFC | 条目 | 状态 | Rocq 定义 | 说明 |
| --- | --- | --- | --- | --- |
| 9110 | 83–109 | 继承 | `FwdReq`、`FwdResp`；`proxy_request`、`given_source` | 运行中的代理满足 HF-I-D 的改写关系 |
| 9110 | 214 | 部分覆盖 | `ProxyDue`、`P_local` 的条件、`ProxyMet`、`local_head_basis`、`proxy_due_met`；`x_relay` | 触发条件与决定依据覆盖；「立即」的等待限制没有表达；见 HF-Q73 |
| 9110 | 215 | 覆盖（MAY） | `LocalOk`、`continue_source` | |
| 9110 | 326 | 覆盖 | `P_forward`、`P_drop`、`proxy_fwd_mix`、`handled_kept`；`PSettled` 的 `Handled` | 原登记为「待做（S4 代理转发 1xx）」 |
| 9110 | §15.5.8 | 覆盖 | `local_407_auth`、`local_407` | 407 带适用于该代理与请求的挑战 |
| 9112 | 102 | 覆盖 | `down_next` | 不与 HTTP/1.0 客户端保持连接 |
| 9112 | 100 | 覆盖 | `down_next`、`up_next` | 两条连接各自 |
| 9112 | 108、109 | 未覆盖 | — | 中间组件的流水线与重试，归 HF-III-H |

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q71 | 「代理转发收到的内容」在流式时怎样表达 | 正式批准（复审）。已按 HF-F87 修正：不转换内容的代理向上游发出的内容（按接收方能知道的程度计算）始终是它从下游收到的内容的开头；分帧可以不同。转换内容的代理只受「头部到齐后才写」约束，其内容对应与流式因果性登记为外部转换契约（`fq_body` 在转换时自动成立，不构成约束） |
| HF-Q72 | 响应方向是否流式 | 正式批准。本阶段整条转发，HF-R5 必须在 M1 闭合前处理 |
| HF-Q73 | 代理收到 100-continue 头部后的义务（条目 214） | 首次评审退回，改为：代理的义务 `ProxyMet` 与源服务器的 `Answered` 分开；代理自己的 100 只在认为下一个服务器只支持 HTTP/1.0 时给出，且不解除义务；欠回答而未转发头部时，本地最终响应只依据头部（事件顺序表达「立即」）；转发头部之后，最终响应由上游决定（`x_relay`）。复审原则批准；按 HF-F83-R1 触发条件改为 `ProxyDue`，待针对性终审后关闭 |
| HF-Q74 | 代理自己的响应 | 正式批准。受外部决定关系 `p_local` 约束；4xx、5xx 继承 `ErrorOk`；407 还须满足 `HFAccess.Challenged`；缓存等非错误响应不另加条件 |
| HF-Q75 | 从未使用的上游连接 | 正式批准。免除完成义务；使用后关闭的上游仍须满足 `Settled`，二者在 `PSettled` 中分开 |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 首次提交没有修改已有定义。整改修改了 HF-III-E 的 `HFExpect.xcfg`：新增字段 `x_relay`，`X_final` 的两条决定依据条件只在 `x_relay = false`（源服务器）时适用；`first_act` 相应加上源服务器前提。源服务器配置下 `XStep` 不变。`HFExpectEx` 的两个配置加上 `false`。复审整改在 `HFExpect` 末尾新增 `CompliantOriginRun`、`origin_basis`，没有修改已有定义。`HFProxyRun` 的 `pcfg` 新增 `p_guard`，`pst` 新增 `seen`，`PSettled`、`CompliantPRun`、`psettle_any`、`proxy_request` 的陈述改变（第 9 节） |
| 依赖影响 | HS、SD-II 与 IV 没有引用 `HFExpect` 与 `HFProxyRun`；第 5 节列出它们可以使用的新入口 |
| 适用范围 | 一个代理、两条连接各一次交换、响应整条转发（第 4 节） |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

## 9. 首次评审整改（HF-F83–F87）

| 编号 | 问题 | 整改 | 位置 |
| --- | --- | --- | --- |
| HF-F83（P0） | 代理的 Expect 义务可由源服务器的 `Settled` 推出，`HeadSent` 不起作用；转发头部之后仍套用源服务器「仅凭头部」的限制 | 新增 `ProxyMet`（已转发头部，或本地的、仅凭头部的最终响应），`PSettled` 不再接受 `Answered`；`P_local` 在欠回答而未转发头部时要求最终响应只依据头部（事件顺序表达「立即」）；本地 100 不解除义务（`local_100_open`）；`xcfg` 新增 `x_relay`，转发的服务器不受源服务器的决定依据条件约束；`proxy_due_met`、`local_head_basis`、`forwarded_head`；三类回归 `local_refusal_e`、`forward_continue_e`、`local_100_open`/`mixed_e` | `HFExpect.xcfg`、`X_final`；`HFProxyRun.P_local`、`PDuty`、`ProxyMet`、`PSettled` |
| HF-F84（P0） | `CompliantPRun` 没有继承 `ClientReq` 与 `WaitOk`；两侧都用 `RoleUA` | 入口加入下游的 `ClientReq`、`WaitOk`、`x_relay = true`，上游的 `RoleProxy`、同一级别；上游使用后才要求 `UpOk`（`PlanOk`、`FwdReq`、`WaitOk`）；`compliant_down`、`compliant_up`；见证 `compliant_e`（正常转发）与 `local_refusal_e`（本地 407，上游未用）通过加强后的入口 | `HFProxyRun.CompliantPRun`、`UpOk`；`HFProxyRunEx.c_dn`、`c_up` |
| HF-F85（P1） | 407 只证明字段非空 | `LocalOk` 的 407 条款要求 `HFAccess.Challenged`（在代理处，含 `p_guard`）；`local_407_auth` 推出存在适用于该代理与请求的挑战，并且凭据被判为缺失；`local_407` 保留为较弱推论；见证 `challenged407`（挑战 `Basic`，由 `challenges_written` 得到） | `HFProxyRun.LocalOk`、`local_407_auth`；`HFProxyRunEx.local407` |
| HF-F86（P1） | 下游关闭就解除全部响应处理义务；`proxy_fwd_all` 不覆盖本地与转发混合 | `pst` 新增 `seen`（下游最终响应决定时上游已读的条数）；`P_local` 的最终响应要求没有未处理的上游临时响应；`Handled` 与 `handled_kept`：最终响应之前读到的临时响应都已处理，之后关闭也不解除，只有在最终响应之前中断的交换免除；`proxy_fwd_mix` 允许混合；回归 `mixed_e` | `HFProxyRun.seen`、`Handled`、`PDuty`、`proxy_fwd_mix` |
| HF-F87（P2） | Q71 把转换代理说成由 `fq_body` 约束 | 修正 Q71、覆盖表与第 4 节：转换代理的内容对应与流式因果性未形式化，登记为外部转换契约；区分 `Causal`（步骤前提）与 `causal_kept`（保持定理）；内容前缀结论不推广到完整消息、尾部字段与任意转换 | `HFProxyRun.Causal` 的注释；第 4、7 节 |

组合检查（评审建议的工程要求）：每组合一层已有执行模型，都逐项检查上一层的合规前提是否继承，不适用的说明角色差异与替代条件，见第 2.3 节第 3 条。

## 10. 复审整改（HF-F83-R1、HF-F84-R1）

| 编号 | 问题 | 整改 | 位置 |
| --- | --- | --- | --- |
| HF-F83-R1（P0） | 代理沿用源服务器的 `Due`，头部与部分正文同时到达时代理义务不触发 | 新增 `ProxyDue`（`Owed` 且头部已到），用于 `P_local` 的条件、`PDuty`、`local_head_basis` 与 `PSettled`；源服务器保留 `Due`；`due_proxy_due`（源服务器的触发是代理触发的特例）、`proxy_due_any`（正文提前到达与否不改变代理义务）、`proxy_due_kept`；回归 `early_body_e`（头部与第一个正文字节一起到达：`Due` 不成立、`ProxyDue` 成立，转发头部后 `ProxyMet` 成立）；「立即」的等待限制标为部分覆盖 | `HFProxyRun.ProxyDue`；第 0、4、6 节 |
| HF-F84-R1（P1） | 合规入口没有约束上游的 `x_relay`，上游可免除 `x_by` 而无替代义务；`CompliantXRun` 有同样的适用范围问题 | `CompliantPRun` 要求 `x_relay (p_up k) = false`；`HFExpect.CompliantOriginRun` 包装源服务器入口；`origin_basis`、`compliant_origin_basis`：源服务器的每条最终响应依据它已收到的、至少包含整个头部的字节满足 `x_by`；`upstream_basis`：合规代理运行中上游的最终响应满足源服务器的决定依据；回归 `upstream_basis_e`、`compliant_origin_e` | `HFExpect.CompliantOriginRun`；`HFProxyRun.CompliantPRun`、`upstream_basis` |

登记待审查（SD-II 反馈，等 #676 评审后决定）：`HFProxy.FwdReq` 不允许代理合并多行字段，而 RFC 9110 §5.3 允许接收方合并。
