# ES-VI-E3-B：跨协议响应转换、分帧与实际交付（ES311–ES320）

ES-VI-E3-A（[`execution-semantics-v31.md`](execution-semantics-v31.md)）把后端交出的每个 HTTP/1.1 响应路由回它的 HTTP/2 原始流，但转发一步只记下“目标流、是否投递”，没有真的发送。本轮补上发送与交付：代理把路由后的响应转换成 HTTP/2 响应，按 ES230 的规范分帧写成帧，用 ES240 自己的发送步骤发到目标流；客户端用 ES240 的接收步骤收帧，ES240 的验证交付 `bresp` 就是客户端接受的响应。

本轮的三条原则：
1. **保持关系独立定义。** `RespPreserved` 不提转换函数，只说转换前后的关系：状态码、保留字段、正文、trailers、方法上下文、信息响应与最终响应的区分；并且写明哪些东西允许丢弃或规范化；
2. **五层分开。** 路由决定（`route`）、可投递（`elig`）、帧发出（`YSSend` 中 ES240 的 `XSend`）、帧接收（ES240 的 `XRecv`）、验证交付（ES240 的 `bresp`，即 ES230 的 `vdel`）各是一层。先证“验证交付 ⇒ 路由与来源正确”（`ESXResp.deliv_source`）；反方向（每个转发的响应最终被交付）需要窗口、调度和活的连接，本轮不声称；
3. **一个响应来源接口，两个实例。** 完整缓冲路径与流式路径给出同一个接口 `ESRespSrc.RespSource`；流式路径还不能连到 HTTP/2 帧，登记为 ES-VI-F 的桥接义务。

新文件：
- `theories/ESRespConv.v`：转换 `cv_info`、`cv_final`、`cv_seq`，保持关系 `RespPreserved`，分帧 `cv_frames`（ES311–ES317，INV202–INV207）；
- `theories/ESXResp.v`：带实际发送的转发模型、不变量、交付来源与主定理（ES318、ES320，INV201、INV208–INV210）；
- `theories/ESRespSrc.v`：共享响应来源接口与两个实例；
- `theories/ESXRespWitness.v`：转换实例、ES240 层收发实例、联合模型中的完整执行实例（ES319）。

ES01–ES310、INV01–INV200 的定义没有改动，IP v1.0 没有改动。不变量见 [`inv-v21.md`](inv-v21.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES311 HTTP/1.1 → HTTP/2 响应转换关系 | `cv_info`（信息响应 → 一个字段块）、`cv_final`（最终响应，按原始请求的方法）、`cv_seq`（若干信息响应加一个最终响应）。复用 `DowngradeAgree` 的响应翻译（`up_fields`、`status3`）。转换是部分的：101、对 CONNECT 的 2xx、100–999 之外的状态、HTTP/2 规则拒绝的字段都没有翻译 | `ESRespConv.cv_info`、`ESRespConv.cv_final`、`ESRespConv.cv_seq`、`ESRespConv.cv_none`、`ESRespConv.cv_info_101` |
| ES312 状态码 ↔ `:status` | 每个字段块以 `:status` 开头，值是 HTTP/1.1 状态码的三位十进制；最终响应的状态码就是 HTTP/1.1 的状态码 | `ESRespConv.cv_status`、`ESRespConv.RespPreserved`（`rp_final`、`rp_info`） |
| ES313 字段转换与 hop-by-hop | 保留的字段恰是 HTTP/1.1 字段去掉连接专用字段、`Connection` 列出的字段、`Transfer-Encoding`、`Content-Length` 之后的全部，名字小写，顺序不变，没有新增；结果中没有 `content-length` | `ESRespConv.Kept`、`ESRespConv.kept_up` |
| ES314 正文、长度与 trailers | 正文原样保留；无内容的响应（1xx、204、304，或回答 HEAD）正文为空。trailers 与字段同样转换。帧中 DATA 的拼接恰是转换后的正文 | `ESRespConv.NormBody`、`ESRespConv.norm_cvb`、`ESRespConv.cv_frames_body` |
| ES315 HEAD 与其他特殊响应 | 方法来自代理记下的原始请求（`xmap` 中的 `q_method`）。回答 HEAD：正文为空，没有 `content-length`；CONNECT 的 2xx、101：没有翻译 | `ESRespConv.cv_head`、`ESRespConv.cv_none` |
| ES316 信息响应与最终响应序列 | 信息响应保持为信息响应、顺序不变、各自状态码不变，101 不在其中；最终响应只有一个，且不是信息响应 | `ESRespConv.RespPreserved`（`rp_info`、`rp_final`）、`ESRespConv.cv_preserved` |
| ES317 复用 ES230 的规范分帧与重组 | 转换结果按 `ESMsgFrame.canon` 分帧；编码与解码状态一致时，客户端重组得到的正是转换结果，再分帧不变；转换结果对原始方法是合法响应（`RespValid`） | `ESRespConv.cv_frames`、`ESRespConv.cv_realize`、`ESRespConv.cv_valid` |
| ES318 路由接到实际发送与接收 | 转发一步（`YSSend`）：取下一个交出的响应，经 `xmap` 得到目标流与原始请求，转换、分帧，用 ES240 的 `XSend` 逐帧发到目标流；流不可投递则丢弃（`YSDrop`），没有翻译也丢弃（`YSNone`）。每个 HTTP/2 流发出的帧恰是代理为路由到它的条目发出的帧，按顺序。客户端的每个验证交付都回答一个路由到这个流、已发送的最终响应，带有 ES310 的完整身份链，按原始方法验证，正文逐字节等于该响应的转换后正文 | `ESXResp.YStep`、`ESXResp.yinv_step`、`ESXResp.DelivOK`、`ESXResp.deliv_source` |
| ES319 实例 | 转换：带 stale `Content-Length`、`Connection: keep-alive, x-hop` 的 200 只剩 `:status` 与 `server`，正文不变；前置 100 成为信息字段块；HEAD、204 无正文；101、CONNECT 的 2xx 无翻译。ES240 层：转换后的 100 + 200 发在流 3 上，客户端按 GET 验证并接受；重置的流 1 上发送失败。联合模型：两个后端都回 200，GET 的响应经转换、分帧、发到流 3、被客户端验证交付；POST 的响应因流 1 已重置而丢弃；交付满足 `DelivOK` | `ESXRespWitness.cvx_normal`、`ESXRespWitness.cvx_info`、`ESXRespWitness.cvx_nobody`、`ESXRespWitness.cvx_none`、`ESXRespWitness.cvx_frames`、`ESXRespWitness.h2_send`、`ESXRespWitness.yr_run`、`ESXRespWitness.yr_deliv` |
| ES320 主定理 | 每条有限执行：不变量 `YInv`；ES250 的 `XInv`；每个转发项都是 ES310 的路由，每个已发送项是转换后的响应（最终：`RespPreserved` 且合法，帧是规范分帧；信息：合法字段块）；没有转发项的流没有发出任何响应帧；任意下一步的验证交付满足 `DelivOK`；转发一步只在可投递的流上发送，只发自己的帧 | `ESXResp.Concl320`、`ESXResp.es320` |

INV201–INV210 见 [`inv-v21.md`](inv-v21.md)。

## 1. 五层

| 层 | 是什么 | 在模型中 | 定理 |
| --- | --- | --- | --- |
| 路由决定 | 响应属于哪个流 | `route`（ES310），每个转发项 `Entry` | `ESXRoute.route_chain` |
| 可投递 | 流此刻能否接受 | `elig`：`YSSend` 要求为真，`YSDrop` 为假 | `ESXRoute.term_no_delivery` |
| 帧发出 | 代理写到流上的帧 | `YSSend` 中 ES240 的 `XSend` 步骤；`ylog` 记下每一帧 | `ESXResp.yinv_step`（`SentLog`、`LogPlan`） |
| 帧接收 | 客户端读到的帧 | ES240 的 `XRecv`，作为 `YJ` 事件自由交错 | `ESXResp.y_lift2` |
| 验证交付 | 客户端接受的响应 | ES240 的 `bresp`（ES230 的 `vdel`），按原始方法验证 | `ESXResp.deliv_source` |

已证方向：验证交付 ⇒ 来源正确（这个流有且只有一个已发送的最终转发项，它的身份链、方法、帧、正文都确定）。未证方向：转发并发送 ⇒ 最终交付。

## 2. 保持关系：保留、丢弃、规范化

| 内容 | 处理 | `RespPreserved` 字段 |
| --- | --- | --- |
| 状态码 | 保留，表示从状态行变为 `:status` | `rp_final`、`rp_info` |
| 原因短语、HTTP 版本 | 丢弃（HTTP/2 没有） | — |
| 普通字段 | 全部保留，顺序不变，名字小写 | `rp_final`、`rp_info`（`Kept`） |
| 连接专用字段、`Connection` 列出的字段、`Transfer-Encoding`、`Content-Length` | 丢弃 | `Kept` |
| 正文 | 原样；无内容的响应（1xx、204、304、回答 HEAD）为空 | `rp_body`（`NormBody`） |
| trailers | 与字段同样转换 | `rp_trail` |
| 信息响应 | 保持为信息响应，顺序与状态码不变；101 不允许 | `rp_info` |
| 方法上下文 | 101 与 CONNECT 的 2xx 不翻译 | `rp_meth` |

转换后由客户端重组得到的字段块，只有在客户端的字段块解码状态与代理的编码状态一致时才等于转换结果（`cv_realize` 在状态一致时给出）。联合执行中这一同步没有证明，是一项桥接义务；正文、路由、来源、方法与合法性不依赖它。

## 3. 两条路径，一个接口

| | 完整缓冲 | 流式 |
| --- | --- | --- |
| 基础模型 | ES250（`ESXRoute`） | ES300（`ESStreamRoute`） |
| 接口实例 | `ESRespSrc.fb_source` | `ESRespSrc.st_source` |
| 唯一所有者 `rs_owner` | `route_chain` | 开始时记下的流，`early_route`、`final_route` 给出唯一请求号 |
| 同流 ⇔ 同所有者 `rs_inj` | `route_same_owner` | 请求号由流唯一确定 |
| 非提前响应有提交 `rs_commit` | 派发位置与 `JId` | `final_route` |
| 提前响应无提交 `rs_nocommit` | 不存在提前响应 | `early_route` |
| 连到 HTTP/2 帧 | 已连（`ESXResp`） | 未连：ES-VI-F 桥接义务 |

## 4. 证明结构

- 转换（ES311–ES316）：`cv_final_ok`、`cv_info_ok` 把转换拆成字段块与正文；字段由 `DowngradeAgree.up_fields` 的性质（`up_fields_no_cl`、`up_fields_allowed`）给出 `Kept`；`status3_code` 给出 `:status`。
- 分帧（ES317）：`ESMsgFrame.canon` 与 `realize` 直接复用；`cv_frames_body` 说 DATA 帧拼接就是正文。
- 发送（ES318）：`YSSend` 用 ES240 的 `brun` 执行 `XSend`；`sends_run` 说这些帧都落在目标流上且 `sent` 变长恰好是这些帧。`gen_ok` 保证槽位仍在这一代，于是目标流的键就是路由给出的键。
- 交付来源：ES240 的 `bresp_sound`、ES228 的 `es228_step` 给出交付流 `y`、`sent y` 的状态折叠为 `SPEnd`、交付正文是 `sent y` 中 DATA 的拼接；由 `SentLog` 与 `LogPlan`，`sent y` 是路由到它的条目的帧依次拼接；信息条目只有一个不带结束标志的 HEADERS，只有最终条目到达 `SPEnd`，于是恰有一个最终条目，正文就是它的转换后正文。
- 实例（ES319）：联合执行按 `ESXRouteWitness` 的执行构造，HTTP/2 一侧的状态用 `vm_compute` 计算，经 `y_lift2`、`y_lift1` 提升到 `YR`。

## 5. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| 保持关系与转换 | 已证 | `cv_preserved`、`cv_valid` |
| 分帧与重组 | 已证（状态一致时） | `cv_realize` |
| 验证交付 ⇒ 路由与来源 | 已证 | `deliv_source` |
| 交付的字段块等于转换结果 | 桥接义务 | 需要字段块编码与解码状态同步 |
| 转发 ⇒ 最终交付 | 未证 | 需要流量控制窗口、调度与活性 |
| 流式路径连到 HTTP/2 帧 | 桥接义务（ES-VI-F） | 接口已统一，帧层未连 |
| 丢弃之后对客户端的回答（例如 502） | 未建模 | `YSNone` 只丢弃 |

## 6. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **方法来自代理自己的记录**（`deliv_source` 中 `mt = q_method q`）。回答 HEAD 时正文必须为空；实现若从响应本身或别的状态推断方法，HEAD 响应的正文可能被当作下一个响应的开头。检查转换时用的是不是原始请求的方法。
- **`Content-Length` 与 `Transfer-Encoding` 在转换时丢弃**（`Kept`）。HTTP/2 中长度由 DATA 帧决定；实现若把 HTTP/1.1 的 `Content-Length` 原样带到 HTTP/2，而它与实际正文不一致（`cvx_normal` 中的 stale 值），下游再降级时可能按错误长度切分。
- **一个流只有一个最终条目到达流结束**（`deliv_source` 最后一项）。信息响应只发不带结束标志的 HEADERS；实现若把 1xx 当作最终响应发出 END_STREAM，或在同一个流上发出第二个最终响应，客户端得到的响应与后端的不对应。
- **101 与 CONNECT 的 2xx 没有翻译**（`cv_none`）。实现若对这些响应照常转换，会在 HTTP/2 流上开出模型之外的隧道语义。
- **只在可投递且仍是同一代的流上发送**（`YSSend` 的 `elig`、`gen_ok`）。槽位重新打开之后，旧代的流号可能在新连接上复用；实现若只按流号发送，可能把响应发给新连接上的同号流。
- **字段块状态同步是独立的风险点**。正文与路由由模型保证，但字段块在编码与解码状态不一致时会被解成别的字段；检查跨流共享的字段块压缩状态在丢弃、重置时如何更新。

## 7. 限制

- 跨协议部分建立在 ES250 的完整缓冲联合模型上，没有提前响应；
- 流式路径只有接口实例，没有连到 HTTP/2 帧（ES-VI-F）；
- 交付的字段块等于转换结果依赖编码与解码状态同步，没有在执行层证明；
- 只有安全性：没有证明转发的响应最终被交付；
- 没有建模丢弃之后代理对客户端的回答；
- 只在模型中证明，没有在任何实现上运行。

## 8. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-F | 双向跨协议端到端：流式路径接到 HTTP/2 帧，字段块状态同步，基于处理证据的重试 |
| ES-F / INV-F | 不再增加协议功能：联合证明、消除重复假设、非空实例、假设审计与冻结 |
