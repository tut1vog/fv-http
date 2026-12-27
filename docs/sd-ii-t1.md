# SD-II-T-I：跨版本 HCC 的首轮实际裁决

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II 研究方向调整（批准 SD-II-T，Cross-Version HCC）进行，叠加在 S-FINAL（`claude/sd-ii-sfinal`）之上。HCC v1 继续冻结，本轮不修改它。HS、IV 的目标不变。任务编号 T01–T20、六个问题与 G1–G10 按用户的《SD-II 研究方向调整及 SD-II-T 阶段任务》。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。构造了第一个可运行的跨版本候选 HCC-X0（准确名称：基于关联键及有限消息视图的跨版本初步候选）（`theories/XCand.v`，判定在 `theories/XStream.v`）。它在 HF 的 HTTP/1.1、HTTP/2、HTTP/3 实例上都有机器检查的裁决（`theories/XRun.v`）。改进有两点。第一，响应归属按每条消息的关联键比较（H1 是位置，H2、H3 是流身份），不比较键之间的次序。第二，目标身份只在两方都已确定时比较，一方没有身份时判 Gap，不再像 HCC v1 那样判 Viol（S3-5）。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？** 都来自 HF 的执行。
   - HTTP/2 同一连接两条流按请求顺序完成、逆序完成：都判 Safe。
   - HTTP/2 中间响应（103）后跟最终响应、合法的提前响应：都判 Safe。
   - HTTP/2 流取消：判 Safe；取消没有记录时判 Gap。
   - HTTP/3 两条请求流独立完成：判 Safe。
   - HTTP/1.1 第二个请求因 close 未获回答：判 Gap。
   - 同一批响应被错误归属：H2、H3 都判 Viol。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 本轮没有做历史回归（属于 T-III），HCC v1 的基线 14/47、9/24、12/20、非请求边界 6 不变。与历史相关的一点是：已知与未知目标并存在 HCC-X0 下判 Gap（`XCand.known_unknown_gap`），两个不同的确定身份仍判 Viol（`XCand.known_known_viol`）。所以 PH-13、PH-14 依赖的目标冲突得到保留。PH-54 按原始目标记录的情形在 HCC-X0 下判 Gap，但这不等于 PH-54 的过强判定已经解决：目标身份须用请求自己的 scheme 构造（F204，已修复），且两方实际访问同一资源仍没有独立依据。
4. **哪些 H1 特有假设被识别、消除或证明必须保留？** 第四节逐项列出 HCC v1 的十项 H1 特有定义。已消除的是全局顺序作为归属依据：H2 逆序完成判 Safe，而按完成次序归属同一执行判 Viol（`XH2.order_proxy_viol`、`XRun.h2_order_proxy`，这是 HCC-X0 上的裁决，不是在冻结的 HCC v1 上构造的违反）。但这一 Viol 依赖两条响应内容不同；内容相同时 HCC-X0 无法区分（F200，`XInst.x0_instance_gap`）。证明必须保留的是：H1 的顺序就是它的关联键（`XStream.h1_reverse_viol`），不是共同安全要求的一部分。字节区间边界、部分读取、408 例外和关闭标志目前仍只有 H1 的表示。
5. **新发现了哪些误判、漏判或表达缺口？** 有四项。
   - 把 H2 的流按一条全局顺序编入 HCC v1 的单一历史，合法的逆序完成会被误判为违反。
   - HF 的 H2 `complete` 与 H3 `exchange` 在定义里固定了“响应在请求的流上”。由 HF 执行导出的观察因此按构造一致（`XH2.hf_cons`），HF 不能单独给出归属违反。
   - 本轮的抽取把服务器一侧镜像为客户端一侧（T1-5），因为 HF 的 H2 会话审计只有客户端。
   - 部分读取的请求没有专门的观察；提前响应能判 Safe，是因为记录的是“已发送的部分”。
6. **距离下一个可实际使用的候选还缺少什么？** 有四项。
   - 服务器一侧的 HF 执行（H2 服务器会话、H3 的 `HFH3Audit.endpoint` 日志），以取代镜像假设。
   - 消息边界与内容在 H2、H3 上的表示，对应 HCC v1 的字节区间与内容起点。
   - 跨跳的转发事务（T-III 的 H2→H1 等组合）。
   - 视图对尾部字段的处理。

## 定向整改（F200–F206）

用户评审 T-I：研究路线通过，HCC-X0 值得继续；完成 F200–F206 后定向复审，再进入 T-II。本节只列整改；T01–T20 表与限制表已同步。

**F200，响应内容相等不能代替响应实例归属（P0）。** `theories/XInst.v` 给历史加上响应实例身份，`XInst.drop` 去掉实例身份得到 HCC-X0 观察。四种情形：

| 内容 | 归属 | HCC-X0 | 有实例证据时（`XInst.XConsI`） |
| --- | --- | --- | --- |
| 不同 | 正确 | Safe（`XInst.diff_ok`） | Safe |
| 不同 | 错误 | Viol（`XInst.diff_bad`） | Viol |
| 相同 | 正确 | Safe（`XInst.same_ok`） | Safe（`XInst.same_bad_instance`） |
| 相同 | 错误 | **Safe**（`XInst.same_bad`） | Viol（`XInst.same_bad_instance`） |

表达缺口的正式见证是 `XInst.x0_instance_gap`：两个历史给出同一个 HCC-X0 观察，一个归属正确，一个归属错误，观察判 Safe。同一缺口也在 HF 执行上成立：`XH2.same_rev` 的两条流都带 `hi`，按完成次序归属得到的观察与正确观察完全相同（`XH2.same_proxy_correct`），HCC-X0 判 Safe（`XRun.h2_same_proxy`）。`XH2.order_proxy_viol` 能判 Viol，只是因为 `hi` 与 `yo` 不同。`Misattributed` 的解释也已收紧：它只说明同一键下两方响应视图不相容，不能区分错误归属与内容被改（`XInst.misattributed_ambiguous`：一个历史每个实例都归属正确、只改了内容，另一个历史交换了两个实例，观察相同）。正式修复放在 T-II（T21–T24）。

**F201，镜像构造使安全结论过于容易。** `XH2.hf_safe` 改为明确定位为镜像观察的结构结论：它不要求 `os` 是 HF 执行，不要求键出现在执行中，`full` 恒为 `True`。对照：空事件序列、两个键，镜像观察判 Safe（`XH2.mirror_empty`）；同一观察在 HCC-X0 下判 Gap（`XRun.x0_empty_gap`），因为视图必须完整。正式 H2 实例的键来自执行：一条流在执行中有请求和响应，当且仅当它是 1 或 3（`XH2.keys_of_runs`）。三种证据从此分开登记：

| 证据 | 含义 | 本轮实例 |
| --- | --- | --- |
| HF 合规执行 | 事件序列是 HF 语义的执行 | `XH2.run_in`、`XH2.run_rev`、`XH2.run_same`、`XH2.run_early`、`XH2.run_early_open`、`HFMultiEx.two_done`、`XH3J.two_rows` |
| 镜像构造 | 一方的记录由另一方复制 | H2 的 `XH2.xobs_of`（服务器一侧）；H3 的写出一侧 |
| 独立端点观察 | 每方的记录来自该方自己的状态或日志 | H1 的 `XH1.xobs_conn`（服务器的 `s_log`、`s_said`）；H3 两个端点的 QPACK 日志 |

T-II 优先消除影响独立安全判断的镜像假设（T25–T28）。

**F202，H3 同一连接的多流执行。** `theories/XH3J.v` 复用 `HFH3Audit`：服务器端点的日志接收流 0、4 的请求字段节，客户端端点的日志接收流 4、0 的响应字段节；每节都是真实的 QPACK 线格式字节（只用静态表），由 HF 解析、解码（`XH3J.wire_ok`），两份日志都是从初始解码器出发的 `HFH3Audit.trace`。`XH3J.two_rows` 证明两行事务构成 `HFH3Audit.completed_set`：两个请求流身份不同，共用同一连接的两份日志，两条响应各自完成。观察取服务器日志完成的请求与客户端日志完成的响应（`XH3J.obs_rows`），HCC-X0 判 Safe（`XRun.h3_joint`）。HF 已给出的同流对应保证（`paired` 包含 `exchange`，`HFH3Audit.same_carrier`）与 HCC-X0 的判断分开：后者比较的是两个端点各自完成的消息，不从 `paired` 推出。HF 的审计只有接收方日志，写出一侧仍是事务行。

**F203，H1 正常完整执行。** `XH1.h1_pipeline_safe` 用 `HFMultiEx.two_done`（两个流水线 GET 都得到回答，`HFMulti.Steady` 可达状态）。客户端一侧取 `c_sent`、`c_got`；服务器一侧不再镜像，取服务器自己的 `s_log`（`Took`）与 `s_said`。HCC-X0 判 Safe（`XRun.h1_pipeline`）。这说明在 H1 上消除镜像假设是可行的。

**F204，H2、H3 目标身份丢失 scheme（P0）。** `XRun.cx_of` 按 `:scheme` 选择固定 scheme 的连接上下文，`XRun.sec` 用它构造目标身份；`:scheme` 缺失或不是 `http`、`https` 时没有目标视图，观察不完整，不再静默当作 `http`（`XRun.scheme_missing`）。回归：现有 H2、H3 正常实例的请求身份都是 https（`XRun.h2_https`、`XRun.h3_https`）；authority、path、query 相同而 scheme 不同判 Viol（`XRun.scheme_viol`）。已有的 `XRun` 裁决全部重新检查通过。`XCand.mfull` 现在要求请求目标的类别是 `TIdent`：`GET *` 与 `GET /` 身份相同、类别不同，HCC-X0 判 Gap，既不是 Safe 也不是 Viol（`XCand.class_gap`；HCC v1 判 Viol，`SFinal.class_split`）。H1 仍用 `SNTarget.cxh`（未加密连接，scheme 为 `http`），这是 H1 实例的连接假设（T1-14）。

**F205，提前响应与取消。** `XH2.early_open` 是 `XH2.early` 去掉最后的重置：请求流在客户端一侧仍半开（`XH2.early_same_streams`）。两者的 HCC-X0 观察相同，裁决都是 Safe（`XRun.x0_lifecycle_gap`）：HCC-X0 看不到请求是正常结束、被中止还是仍在发送，这是登记的表达缺口（T1-9），生命周期的正式修改放在 T-II（T29–T32）。取消已进入正式候选：HF 的取消执行在记录取消时判 Safe（`XRun.h2_cancel`），没有取消记录时判 Gap（`XRun.h2_cancel_unrecorded`）。

**F206，候选的声明范围。** 本轮候选准确命名为“HCC-X0：基于关联键及有限消息视图的跨版本初步候选”。`XH2.order_proxy_viol` 是 HCC-X0 对错误按序归属的裁决，不能登记为冻结 HCC v1 上已证明的反例。尚存问题登记为 T1-9 至 T1-16，并分配到 T-II 的任务。

## T01–T20 对照

| 编号 | 任务 | 结果 |
| --- | --- | --- |
| T01 | HF 的 HTTP/2 语义入口 | `HFH2AuditSession.run`、`complete`、`session_exchange`、`associated`；HF 的 H2 会话审计只有客户端一侧 |
| T02 | 单请求单响应执行 | HF 自带 `HFH2AuditEx.finish_existing`；本轮 `XH2.in_1` |
| T03 | 同一连接多请求并发 | `XH2.run_in`、`XH2.in_1`、`XH2.in_3`：流 1、3 共用一次执行 |
| T04 | 不同流以不同顺序完成 | `XH2.run_rev`、`XH2.rev_1`、`XH2.rev_3`；两次执行的每条流消息相同（`XH2.same_streams`） |
| T05 | 提取通信事实，检查 HCC v1 | `XH2.xobs_of`；HCC v1 的表达缺口见第四节 |
| T06 | 请求与响应在同一流上的归属 | `XH2.hf_cons`（HF 按流身份投影）；归属错误 `XH2.order_proxy_viol` |
| T07 | 中间响应与最终响应 | `XH2.int_1`（103 后接 200，HF 的 `response` 成立）、`XH2.interim_safe`、`XRun.h2_interim` |
| T08 | 请求尚未发送完时的提前响应 | `XH2.run_early`、`XRun.h2_early`；去掉重置的执行 `XH2.run_early_open` 得到同一观察（`XRun.x0_lifecycle_gap`，T1-9） |
| T09 | 取消、重置与未完成通信 | HF 的 `cancelled_request`；正式候选上 `XRun.h2_cancel`（Safe）、`XRun.h2_cancel_unrecorded`（Gap） |
| T10 | HCC 的顺序、完整性、终止假设是否适用 | 顺序不适用（第四节第 1、4 项），完整性按键适用（`XStream.XComplete`），终止需要取消记录（`cx`） |
| T11 | HF 的 HTTP/3 入口 | `HFH3Lifecycle.exchange`（`rid = qid`）、`HFH3Audit.paired`、`completed_set`；连接日志 `XH3J.server`、`XH3J.client` |
| T12 | 单请求完整通信 | `XH3.stream0` |
| T13 | 多请求流并发 | 同一连接的两个事务 `XH3J.two_rows` |
| T14 | 不同请求流独立完成、终止 | 客户端日志先完成流 4（`XH3J.cjournal`）；`XRun.h3_joint` |
| T15 | 提取通信事实，检查 HCC v1 | `XH3.xh3`；缺口同 T05 |
| T16 | HCC v1 中依赖 H1 的定义 | 第四节 |
| T17 | 可直接复用的定义 | 第四节 |
| T18 | 需要协议特有观察的定义 | 第四节 |
| T19 | 最小可运行的 HCC-X 候选 | `XCand.mok`、`XCand.mfull`、`XCand.XSafe` 等（HCC-X0） |
| T20 | H1、H2、H3 各至少一个完整实例上的裁决 | H1：`XRun.h1_pipeline`（Safe，服务器侧取自 HF）、`XRun.h1_unanswered`（Gap）；H2：`XRun.h2_inorder`、`XRun.h2_reverse`、`XRun.h2_cancel`（Safe），`XRun.h2_order_proxy`（Viol），`XRun.h2_same_proxy`（同内容错配判 Safe，F200 缺口）；H3：`XRun.h3_joint`（Safe）、`XRun.h3_swapped`（Viol） |

## 一、首个对照：多路复用连接上的响应归属（`theories/XStream.v`）

一跳两方。每条消息带关联键 `k`：HTTP/2、HTTP/3 上是流身份，HTTP/1.1 上是该消息在连接中的位置。观察 `XStream.xobs` 记录五样东西：

- `wq`、`rq`：客户端写出、服务器读到的请求，各带键与本方的视图。
- `wr`：服务器写出的响应，带它所回答的请求的键（H2、H3 上就是写出它的流）。
- `rr`：客户端自己的归属，即它把哪个响应当作键 `k` 的请求的回答。
- `cx`：没有响应就被取消的流。

`rr` 是客户端的记录，不是 HF 的 `HFH3Audit.paired` 或 `HFH2AuditSession.associated`。后两者在两端假设了同一个键，本观察则检查键（见第二节的风险）。

- 一致（`XStream.XCons`）：读到的每个请求都是同一键下写出的请求且视图一致；客户端归属给键 `k` 的每个响应都是服务器为 `k` 写出的响应且视图一致。不比较键之间的次序（`XStream.cons_perm`：写出与归属的任意重排都不改变一致性）。
- 完整（`XStream.XComplete`）：写出的请求都被读到，每个请求要么有归属的响应、要么被取消，视图都已记录。
- 错误归属（`XStream.Misattributed`）推出违反（`XStream.misattributed_viol`），因为每个键只有一个写出的响应（`XStream.key_unique`）。

评审第三节的对照实例：

| 实例 | 预期 | 结果 | 定理 |
| --- | --- | --- | --- |
| H1 正常流水线请求 | Safe | Safe | `XStream.h1_pipeline_safe` |
| H2 两条流按请求顺序完成 | Safe | Safe | `XStream.h2_inorder_safe` |
| H2 两条流逆序完成 | Safe | Safe | `XStream.h2_reverse_safe` |
| H3 两条请求流独立完成 | Safe | Safe | `XStream.h3_two_safe` |
| H2、H3 不同流上的响应被错误归属 | Viol | Viol | `XStream.h2_swapped_viol`、`XStream.h3_swapped_viol` |
| 合法的流取消 | Safe 或观察缺口 | Safe（取消记录在观察中）；未记录取消则为 Gap | `XStream.h2_cancel_safe`、`XStream.h2_missing_gap` |
| 缺失关键归属证据 | Gap | Gap | `XStream.h2_unrecorded_gap` |
| 合法的提前响应 | Safe 或观察缺口 | 抽象实例中请求视图未记录，判 Gap（`XStream.h2_early_gap`）；HF 执行中记录已发送的部分，判 Safe（`XH2.early_safe`） | `XStream.h2_early_gap`、`XH2.early_safe` |
| 已知目标身份与未知目标身份并存 | 按独立事实判断 | HCC-X0 判 Gap（HCC v1 判 Viol，S3-5）；两个不同的确定身份判 Viol | `XCand.known_unknown_gap`、`XCand.known_known_viol`、`XCand.same_safe` |

最关键的一对是 `XStream.h2_reverse_safe` 与 `XStream.h2_swapped_viol`：两者写出同样的响应、次序也相同（`XStream.same_writes`），只在客户端的归属上不同。所以接受逆序完成没有丢掉归属完整性，拒绝错误归属也没有依赖全局顺序。

HTTP/1.1 的情形说明顺序在哪里：H1 的键就是位置，服务器把两个响应按相反次序写出，客户端按次序读，就是把每个响应归给了另一个请求（`XStream.h1_reverse_viol`）。H1 的“全局顺序假设”在这里正是它的关联方式，而不是共同安全要求的一部分。

## 二、HF 入口核查

| 研究对象 | HF 入口 | 已核查的内容 |
| --- | --- | --- |
| H2 连接执行 | `HFH2AuditSession.run` | 客户端一侧、解压后的观察，两个方向共用一本流状态簿 |
| H2 完整交换 | `HFH2AuditSession.complete`、`session_exchange` | `associated`：请求与响应都按同一流身份 `i` 投影（`project i`） |
| H3 请求响应对应 | `HFH3Audit.paired` | `same_carrier`：`rid = id`，即响应流就是请求流 |
| H3 多事务执行 | `HFH3Audit.completed_set` | 每行都是 `paired`；`one_response` 给出每个请求一个响应 |

评审指出的两个风险在这里都成立：

- HF 的 H2 `complete` 与 H3 `paired` 都在定义里把响应放在请求的同一个流上。HF 保证的是“合规端点的投影按流身份对应”，不是“某个组件实际把哪个响应交给了哪个请求”。所以 HCC-X 必须把归属作为本方的记录（`rr`）独立检查，不能把 HF 的对应当作归属安全的依据。
- 由 HF 的执行导出 `xobs` 时，合规端点会得到一致的观察。违反只能来自不按流身份归属的组件，例如做协议转换的代理在两侧连接之间映射流。这正是 T-I 需要具体实例的地方。


## 三、HF 执行与 HCC-X0（`theories/XH1.v`、`theories/XH2.v`、`theories/XH3.v`、`theories/XCand.v`、`theories/XRun.v`）

**HTTP/2。** 本轮构造的执行都是 `HFH2AuditSession.run` 的真实执行。`XH2.inorder` 与 `XH2.reverse` 是流 1、3 上的两个 GET，响应分别带 `hi` 与 `yo`，按两种次序完成。每条流的交换都是同一执行上的 `session_exchange`（`XH2.in_1`、`XH2.in_3`、`XH2.rev_1`、`XH2.rev_3`）。另有三个执行：`XH2.early` 是请求头不带 END_STREAM、服务器完整回答、客户端随后重置；`XH2.interim` 是 103 后接 200；HF 自带的 `cancelled_request` 是取消。

**HTTP/3。** 流 0、4 各是一个被接受的 `HFH3Lifecycle.exchange`（`XH3.stream0`、`XH3.stream4`），两者之间没有任何关系。

**HTTP/1.1。** HF 的客户端连接 `HFClientConn.KStep` 把读到的每个响应连同它所属请求的序号一起记录（`c_got`，键是 `c_owner`），所以 H1 的关联键是 HF 给出的。`XH1.h1_unanswered_gap` 用 HF 的 `second_unanswered` 执行。

**HCC-X0。** 视图由 HF 消息计算：方法、目标（HCC v1 的固定身份，H2、H3 用 `:authority` 作 Host）、内容（`XRun.h2view`、`XRun.h3view`、`XRun.h1view`）。方法与内容在两方都记录时比较；目标只在两方身份都已确定时比较（`SFinal.tok_u`）。请求的目标没有身份时，观察不完整。

## 四、HCC v1 中依赖 HTTP/1.1 的定义（T16–T18）

| # | HCC v1 的定义 | H1 特有之处 | 判断 |
| --- | --- | --- | --- |
| 1 | 请求身份：写出与读到的第 j 个请求按位置对齐（`SHist1.role_not_hcci` 比较 `nth j`） | 位置即身份 | 概念可复用，键须协议特有（T18）；H2、H3 用流身份 |
| 2 | 消息边界：一条字节流上的区间，`Seq`、`Excl` | 单一字节流 | 协议特有（T18）；H2、H3 是流内帧 |
| 3 | 响应归属：实例 `ig` 与记录 `ic` 带请求序号 | 序号由顺序得出 | 归属一致性可复用（`XStream.XCons`），序号的来源协议特有 |
| 4 | 部分读取：进行中的读取从历史中下一个请求的起点开始（`RHccI.CompatRI`） | 全局顺序 | 协议特有；H2、H3 的部分读取在流内 |
| 5 | 408 例外（`strip`，连接级响应） | H1 的连接级响应 | 协议特有；H2、H3 的连接级事件（GOAWAY、连接错误）没有表示 |
| 6 | 结束标志 `rend`、`rclose` 与 `EndWF` | H1 的关闭语义 | 协议特有；H2、H3 是 END_STREAM 与重置（`cx`） |
| 7 | 转发关系 `fq`、`fr`（按序号） | 序号 | 概念可复用，键协议特有；T-III |
| 8 | 视图中的内容起点 `qs`（字节偏移） | 字节偏移 | 协议特有；H2、H3 内容是 DATA 帧 |
| 9 | 目标视图 `tview_of` 与 Host | Host 字段与连接的 scheme | 可复用：H2、H3 以 `:authority` 代入，scheme 取 `:scheme`（`XRun.sec`、`XRun.cx_of`，F204） |
| 10 | `ExpectTie` 与 100-continue | 连接顺序 | 待定；H2、H3 的 Expect 在流内 |

可直接复用（T17）的有：每条消息上的视图比较（方法、目标、字段）、Safe/Viol/Gap/Ill 的四种裁决结构、“视图都已记录才完整”的完整性。必须用协议特有观察（T18）的有：关联键、消息边界、部分读取、终止与连接级事件。

把 H2 的流按完成次序编入一条全局顺序，正是第 3 项按位置归属的做法。同一个 HF 执行按完成次序归属时 HCC-X0 判 Viol（`XH2.order_proxy_viol`），按流身份归属时判 Safe（`XH2.reverse_safe`）。这说明 HCC v1 存在依赖 H1 全局顺序的表达限制；它不是在冻结的 HCC v1 上构造的违反（F206）。

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| T1-1 | T01–T20、六个问题、G1–G10 原文 | DONE（已取得） |
| T1-2 | 视图由 HF 消息计算（`XRun`）；H1 的 HF 实例原只有 Gap | DONE：`XRun.h1_pipeline`（F203）；H1 的 Viol 仍是抽象实例（`XStream.h1_reverse_viol`） |
| T1-3 | 部分读取的请求没有专门的观察 | OPEN |
| T1-4 | 只有一跳；转发事务一致未表示（T-III） | OPEN |
| T1-5 | 服务器一侧由客户端一侧镜像（同一连接、按序交付）：HF 的 H2 会话审计只有客户端 | PARTIAL：H1 已用服务器自己的记录（F203），H3 两个接收端点各自的日志（F202）；H2 仍镜像，写出一侧仍取自执行或事务行；T-II（T25–T28） |
| T1-6 | H3 的连接日志（`HFH3Audit.endpoint`、`paired`、`completed_set`）未构造 | DONE：`XH3J.two_rows`（F202） |
| T1-7 | `XRun.h2view` 原取第一个头部块，带 103 的流会取到中间响应 | DONE：改为第一个非 1xx 的头部块（`XRun.h2_interim`） |
| T1-8 | HF 的 H2 `complete` 与 H3 `exchange` 固定“响应在请求的流上”，由 HF 执行导出的观察按构造一致；归属违反只能来自不按流身份归属的组件 | 记录 |
| T1-9 | 响应实例身份：内容相同的两条响应交换后观察不变（`XInst.x0_instance_gap`、`XRun.h2_same_proxy`）；`Misattributed` 不区分错误归属与内容被改（`XInst.misattributed_ambiguous`）；生命周期：提前响应后终止与仍在进行得到同一观察（`XRun.x0_lifecycle_gap`） | OPEN：T-II T21–T24（实例身份）、T29–T32（生命周期） |
| T1-10 | `XRun.h1view` 把所有响应的方法分量记为 `rsp`，不区分状态码 | OPEN：T-II T33–T36 |
| T1-11 | `XRun.h3view` 取第一个 `Headers`，可能把中间响应当作最终响应（H2 已改，T1-7） | OPEN：T-II T29–T32 |
| T1-12 | `XCand.mok` 不比较消息角色 `mq`；`XStream.XWF` 不要求每个取消键都有对应请求，悬空的取消记录可能被接受 | OPEN：T-II T33–T36、T37–T40 |
| T1-13 | `XStream.XComplete` 要求每条写出都被读取，未被接收即取消的正常行为可能判 Gap；`NoDup` 限每键一条响应记录，无法保留多个中间响应实例；只有三种裁决，没有正式的 Ill | OPEN：T-II T29–T32、T37–T40 |
| T1-14 | H1 实例的目标身份用 `SNTarget.cxh`（未加密连接，scheme 为 `http`）；H3 的 `:path` 用 HF 示例的 `//` | 记录 |
| T1-15 | H2 的 `:scheme` 只接受小写的 `http`、`https`，其余都没有目标视图 | 记录 |
| T1-16 | H3 端点日志只有静态表的 QPACK 字段节；HF 的审计没有发送方日志 | 记录 |
