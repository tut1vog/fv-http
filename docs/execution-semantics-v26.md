# ES-VI-E1-B：ES 与 IP 的语义桥接（ES251–ES260）

ES-VI-E1（[`execution-semantics-v25.md`](execution-semantics-v25.md)）在第 6 节登记了 ES250 与 IP 链定理之间的四项桥接义务 B1–B4。本轮在完整缓冲模型下处理它们。IP 的链定理（`IPXUnify.ipu_h2` 等）陈述在 `H2Chain` 的字节级联合执行上：线上帧、RFC 9113 连接状态机、HPACK 解码、nginx 的请求解码与转发、单个后端连接，来源见证是字节位置 `OriginP`。ES 的请求方向（ES240）陈述在抽象帧、抽象解码器接口与 `H2Msg.accept` 上。

本轮的做法：
- 只证单向精化：具体字节级执行 ⇒ ES 的请求接收语义；
- 不假设两种来源见证相同：IP 的来源是字节位置上的 `OriginP`，ES 的来源是接收方把帧路由到的流。本轮证明的是，在同一条执行上两者指向同一个流，且给出一致的请求；
- 一般结论不成立的地方，给出适用范围或形式化分离；
- 不修改 IP 的任何文件，只在 ES 一侧复用 IP 的定理。

新文件：
- `theories/ESBridge.v`：B4（ES252、ES253）与 B3（ES254）；
- `theories/ESBridgeRun.v`：ES255、B1（ES256），INV141–INV144、INV149；
- `theories/ESBridgeIP.v`：B2（ES257、ES258），ES259、ES260，INV145、INV146、INV148、INV150。

ES01–ES250、INV01–INV140 与 IP v1.0 都没有改动。不变量见 [`inv-v15.md`](inv-v15.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES251 三套表示的对应 | 线上帧到 ES 抽象帧的抽象 `absf`：HEADERS 去掉填充与优先级，CONTINUATION 原样，DATA 去掉填充，其他帧不是请求帧。ES 的单连接接收方 `rstep` / `rrun` 直接由 ES 的帧守卫 `ESFrame.cstep`、ES 的解码函数 `ESBi.qrout` 与消息步骤 `ESMsgFrame.mev` 组成。适用范围 `Scope`：每一帧都被接受，且整条帧序列能被 `H2Wire.glue` 组装 | `ESBridgeRun.absf`、`ESBridgeRun.rstep`、`ESBridgeRun.rrun`、`ESBridgeRun.Scope` |
| ES252 完整请求到三元视图（B4） | `spec_view_mr q x` 就是把 `spec_full_mr q x` 的请求投影到 `(方法, 目标, 正文)`。在 ES 的写类 `qw_ok` 上，无论写成 `qw_bytes`（ES）还是 nginx 的 `qw_bytes_sp`（IP 第二跳），完整读方提交的请求的视图都是写的视图，剩余字节恰是后续字节。只依赖视图的性质在两个读方之间互相迁移。投影会丢失字段：存在两条输入，视图提交相同而完整提交的字段不同 | `ESBridge.full_view`、`ESBridge.view_of_full`、`ESBridge.view_transfer`、`ESBridge.view_loses` |
| ES253 相同的消费边界 | 在任意输入上，两种读方同时接受、拒绝或等待；接受时剩余字节与关闭标志相同。ES 的写类包含在 IP 的写类 `qw_ok_ws_rt` 中，两种读出在其上一致 | `ESBridge.same_boundary`、`ESBridge.common_class` |
| ES254 解码与降级（B3） | nginx 的字段循环接受时，RFC 投影的字段循环也接受，且伪首部相同。nginx 与某个 RFC 配置都接受同一个首部段与 DATA 时，nginx 解码出的请求（IP 的 `Dec2`）与 ES 的降级 `h1_req t q` 方法、正文相同；在 origin-form 与原样路径（`t_base`）下目标也相同。两种解码器不是同一个函数：nginx 接受所有 RFC 配置都拒绝的首部段（值带前导空白）；nginx 拒绝某 RFC 配置接受的首部段（TRACE）；两者都接受时，保留的字段可以不同（nginx 丢弃 `a@b`） | `ESBridge.ngx_split`、`ESBridge.ngx_rfc_pseudos`、`ESBridge.dec_agree`、`ESBridge.dec_obs`、`ESBridge.dec_sep` |
| ES255 HPACK 与抽象解码接口 | `hq` 是 `Hpack.hdecode_st` 交换结果顺序后的函数，是 ES 解码器接口的一个实例 | `ESBridgeRun.hq`、`ESBridgeRun.hq_iff` |
| ES256 字节级执行 ⇒ ES 请求接收（B1） | 对具体联合执行的每个可达状态，只要在适用范围内，ES 的接收方都能在同一帧序列上运行，结束于该执行的 HPACK 状态，并与每个流的输入相关（首部段、DATA 列表、尾部段相同）。这一结论在每个前缀上都成立，特别是在每次提交时。ES 的消息完成时，具体输入的首部段就是它的首部，DATA 拼接就是它的正文。分离：具体连接接受 ID 为 3 的第一个流，而 ES 的核心在一个槽位上按 1、3、5… 编号，所以流身份的对应一般是重命名，不是恒等 | `ESBridgeRun.b1_run`、`ESBridgeRun.b1_prefix`、`ESBridgeRun.b1_log`、`ESBridgeRun.b1_hpack`、`ESBridgeRun.b1_msg`、`ESBridgeRun.sid_sep` |
| ES257 提交编号、流键与字节来源（B2） | IP 的字节位置足迹（`WFoot`：携带消息部分、标为该流的帧）恰是 ES 接收方路由到该流的帧。第 i 次提交的流由执行自己的日志给出，没有流被提交两次 | `ESBridgeIP.b2_foot`、`ESBridgeIP.b2_commit`、`ESBridgeIP.b2_unique` |
| ES258 同一后端提交的来源判断 | 对后端的每个最终提交 `c`，IP 给出唯一来源 `i`（日志项 `e`、解码请求 `x`）。在同一条执行上可以证明：`e` 的流是第 i 次提交；ES 接收方在那次提交时与 `e` 的输入相关；只要 ES 对该流的消息完整且在某 RFC 配置下 `ReqValid`，ES 请求的降级与 `x`、与 `c` 在方法、目标、正文上都一致 | `ESBridgeIP.es260`（最后一项） |
| ES259 在共同执行范围内实例化 `ipu_h2` | 在 IP 的具体实例（`IPXUnify.ipu_h2_nonempty` 的 SD140 参数）上，ES260 的全部结论成立。SD140 的执行在适用范围内，ES 接收方交付它的两个请求：POST /a 正文 "hi"，GET /b。每个请求都与 IP 对同一流的解码请求一致 | `ESBridgeIP.es259`、`ESBridgeIP.es260_nonempty` |
| ES260 联合桥接定理 | 在 `ipu_h2` 的全部前提下，对同一个可达的 `K`、`h` 与同一组见证 `hx t1 t3`：`ipu_h2` 的结论原样成立；B1（ES 接收方与执行相关）；B2（足迹对应、提交不重复）；ES258 的逐提交一致 | `ESBridgeIP.Concl`、`ESBridgeIP.es260` |

INV141–INV150 见 [`inv-v15.md`](inv-v15.md)。

## 1. 三套执行表示

| 表示 | 帧 | 解码 | 请求判定 | 身份 | 来源 |
| --- | --- | --- | --- | --- | --- |
| IP / `H2Chain` | `H2Wire.frame`，`H2State.conn_recv` | `Hpack.hdecode_st` | `NgxH2.ngx_h2_section`（`Dec2`） | 客户端选的 Stream ID，一条连接 | `OriginP`：字节位置（帧位置） |
| ES 接收（本轮） | `ESFrame.xframe` = `absf` 的像 | 接口 `qdec`，实例 `hq` | `H2Msg.accept`（`ReqValid`） | 同一流号 | 接收方的路由（`xsid`） |
| ES240 / ES250 | 同上，另有发送方自动机与窗口 | 同上 | 同上 | 核心分配的键 `(槽位, 代次, 2n+1)` | `xmap` 与派发链 |

本轮建立的是前两行之间的对应。第二行与第三行共享 `ESBi.qrout`、`ESFrame.cstep`、`ESMsgFrame.mev`，但第二行没有核心生命周期、流量控制窗口与发送方自动机（见第 6 节）。

## 2. B4：两种读方

- `full_view`：两种读方都是 `Spec.spec` 加一个投影，所以边界、剩余字节、关闭标志、拒绝与等待都相同（`same_boundary`）。
- 能迁移的性质：只依赖 `(方法, 目标, 正文)` 的性质（`view_transfer`），以及 IP 的 `obs_method`、`obs_target`、`obs_body`（`ESXHttp.view_obs`）。
- 不能迁移的性质：依赖字段的性质，例如 IP 的字段观察 `obs_O`、`NgxFinal`、`FrameOK`。`view_loses` 给出两条 Host 不同的输入，它们的视图提交相同、完整提交不同。
- 写类：ES 的 `qw_ok` 包含在 IP 的 `qw_ok_ws_rt` 中（`common_class`）。反过来不成立：nginx 的写可以带字段值的边缘空白（`NgxH2.ngx_dev_edge_ws`），在 IP 的写类中但不在 ES180 的 HTTP 实例 `qw_ok` 中。所以 ES180 的 HTTP 实例不能原样作为 IP 第二跳的读方；B4 在 ES 一侧只到读方层面。

## 3. B3：两种解码

- 共同域上的一致（`dec_agree`）：前提是 nginx 接受首部段并给出请求 `rin`，某个 RFC 配置也接受同一首部段与同一 DATA 拼接（尾部段任意）。结论是 `h1_req t q` 与 `rin` 的方法、正文相同；`t` 为 origin-form 且路径原样时目标也相同。
- 分离（`dec_sep`）：三个方向的反例都来自已有的 nginx 模型实例，没有新增假设。B3 只能作为“共同域上三个观察量一致”成立，不能作为解码器相等成立。

## 4. B1：字节级执行到 ES 请求接收

- 适用范围 `Scope`：每一帧都被接受（`forallb snd`），帧序列能被 `glue` 组装。前者排除流错误后的帧：具体模型仍为 HPACK 同步解码这些帧，但不改变流输入；ES 中对应的是核心已重置流上的迟到帧，需要核心状态，接收方层面没有。后者保证字段块连续，这正是 ES 的帧守卫 `cstep` 要求的。
- 对应不变量 `RInv`（INV141）在每一帧上保持（`rinit_step`），并且 ES 的一步在具体的一步存在且满足纪律时也存在。所以 ES 接收方在适用范围内从不卡住。
- `glue_dok`：`glue` 组装的序列满足纪律。`dok` 对前缀封闭，所以结论对每个前缀成立（`b1_prefix`），特别是每次提交时的日志输入（`b1_log`）。

## 5. B2：来源

- IP 的第一跳（`SDGenericH2`）的写是流，足迹是该流的帧位置。`b2_foot` 证明这些帧位置恰是 ES 接收方路由到该流的帧位置。
- 提交位置：第 i 次提交、第 i 个写、第 i 个日志项是同一个位置（`b2_pos`）。
- 两种来源的一致是推出来的：ES260 中 IP 的 `OriginP` 给出 `i`，然后由执行的日志推出流，再由 B1 推出 ES 在该流上的消息，最后由 B3 推出请求一致。没有任何一步假设两种见证相等。

## 6. B1–B4 的证明状态

| 义务 | 状态 | 已证部分 | 未证部分与原因 |
| --- | --- | --- | --- |
| B1 | 部分 | 字节级执行 ⇒ ES 请求接收语义（`ESBi.qrout`、`cstep`、`mev`），HPACK 状态与流输入对应，适用范围内的每个前缀 | 到完整 `ESBi.bstep` 的模拟：核心生命周期（`MSubmit`、`MStart` 的并发上限）、流量控制窗口、发送方自动机、被拒帧对应核心重置后的迟到帧。流身份需要重命名（`sid_sep`）。反方向（ES 执行都有字节级实现）未做，按要求暂缓 |
| B2 | 适用范围内已证 | 足迹与路由一致；提交位置；逐提交的来源判断与请求一致（`es260`） | 适用范围外（有被拒帧或字段块不连续）。与 ES250 的 `xmap` / 派发链的对应，依赖 B1 的完整模拟 |
| B3 | 共同域上已证，一般情形有分离 | 方法、目标、正文一致 | 解码器不相等（`dec_sep`）；字段只在两者都保留时可比 |
| B4 | 读方层面已证，一般情形有分离 | 投影、相同边界、写类包含 | 视图不保留字段（`view_loses`）；nginx 的写类不在 ES180 HTTP 实例的写类中 |

所以 ES260 组合的是 IP 的链定理与 ES 的请求接收语义（ES240 的请求方向函数），不是与 ES250 的完整联合执行。

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **nginx 与 RFC 接收方在首部段上的分歧**（`dec_sep`）。在跨协议链中，前端用 nginx 的判定，ES 与 IP 的理论用 RFC 的判定。三类分歧中，“nginx 接受、RFC 全部拒绝”（值带前导空白）最值得关注：该请求在模型的 ES 一侧根本不会交付，而 nginx 会转发它。后端若按 RFC 判定，就会出现两跳之间的判定差。
- **字段在视图层不可见**（`view_loses`）。只比较方法、目标、正文的工具，不能发现 Host 或其他字段在跳之间的变化。
- **流 ID 不是 ES 的身份**（`sid_sep`）。客户端可以跳过流号。实现若假设流号连续，或用流号计算位置，与模型不一致。
- **适用范围外的帧**。被拒帧仍需要 HPACK 解码以保持同步（`H2Glue.in_run_ok_hst`），但不进入流输入。B1 没有覆盖这类执行，也就是说，模型对“流错误后到达的帧”的处理没有与 ES 的迟到帧语义对齐，这是继续检查的切入点。

## 8. 限制

- 只有单向精化，没有反方向；
- 适用范围要求每一帧都被接受、字段块连续；
- 没有到 `ESBi.bstep` 与 ES250 联合执行的完整模拟；
- 具体模型只有一条前端连接、一个后端连接；
- 仍是完整缓冲；
- 已登记的开放问题（后端响应内容由环境给出；完整双向模型没有一般的可实现性证明）不变；
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E2 | 流式转发、部分写入、提前响应 |
| ES-VI-E3 | HTTP/1.1 响应 → HTTP/2 流的反向映射 |
| ES-VI-F | 双向跨协议端到端；可在此补 B1 到完整 `ESBi.bstep` 的模拟 |
| ES-F | 总结、假设审计、冻结 |
