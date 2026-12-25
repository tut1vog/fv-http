# HTTP 标准安全性 HS-IV-F（HS171–HS180）：直接在协议线的连接执行上证明无走私

上一轮（HS-IV-E）把协议线的**单次交换**关系放进了前提，组合方式仍是 HS 自己的 `HSMain.gexec`。本轮去掉了那一层：定理的前提只有 `HFConn.JRun`——协议线的客户端与服务端在一条连接上的一次运行——结论是 HS 的，没有 SD 1.0 链式走私。观察由运行本身算出，`HopSI`、`Exclusive`、读写边界相等都不是假设，而是结论。

Rocq 改动：新增 `theories/HSJoint.v`（35 条结果），`theories/HSTrip.v` 追加 10 条（HS-F79、HS-F80、HS-F84 的整改）。HS 二十个文件<!-- hs-count: HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRel HSResp HSSend HSSpec HSTrip = 601 -->共有 601 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改。

交叉评审后按 HS-F83–F86 又做了四项整改，内容在第 2 节之后的「本轮整改」一节。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
在**一条连接的请求方向**上**是**：对协议线连接语义的任意一次运行 `JRun c d jfresh (k, s)`，该运行的 SD 1.0 观察上没有链式走私（`HSJoint.hs_conn_no`），非空见证是两条流水线 GET 的完整运行（`HSJoint.hs_conn_nonvacuous`）。对「完整的形式化 HTTP/1.1」**仍然 OPEN**：响应方向、消耗字节却没有取走请求的拒绝、代理改写、多连接都不在载体里。

**问二：如果不能，需要补充什么条件？**
还缺三件：响应方向的归属（`HFAssoc.Answers` 在 HS 的载体里仍无位置）、拒绝所消费字节的记账、以及代理转发的改写语义。它们都不是「再加一个假设」能补的，需要把载体扩到下行字节。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查 590 条结果都闭合在全局上下文中（无公理、无 `Admitted`），并核对 HS 导入闭包里的 278 个模块都在 `origin/main`。

**问四：原始命题是否已经回答？**
没有。但本轮把「HS 自建的组合模型」这一层从请求方向的结论里拿掉了：`hs_conn_no` 的前提里没有 `gexec`，也没有任何边界假设。

## 1. 本轮的正式结果

| 编号 | 名字 | 陈述 | 依据 |
| --- | --- | --- | --- |
| HS171 | `reader_compliant_server_backed`、`reader_compliant_iff` | **HS-F79 整改**：`ReaderCompliant be ⟺ ServerBacked lim lv e be`，对任意限额、级别与结束状态 | `Ambiguity.allowed_accept_iff` 给出某个 RFC profile 的 `Req`，`Mono.profile_le_lenient_req` ＋ `Mono.Req_mono` 把它抬到 `Req lenient_req`，这正是 `ServerSays` 读构造子的前提 |
| HS171 | `hf_compliant_iff` | 因此 `HFCompliant t ⟺ GCompliant OctetSender t`：HS-IV-E 与 HS-IV-D 的执行域**逐点相同** | HS171 ＋ `HSTrip.trip_sent_iff` |
| HS171 | `trip_took`、`trip_got_boundary` | **HS-F80 整改**：从 `Trip` 的 `t_acts` 取出**实际发生**的读取；在 `got = Some q'` 时直接给出边界（消费字节数 = 客户端发出字节数，且载体满足 `HopSI` 与 `Exclusive`） | `HFDuplex.ServerActs` 的 `SA_serve` ＋ `HFServerRead.server_agree` |
| HS171 | `trip_none_no_read`、`TripObs`、`trip_obs_exists`、`hs_trip_exchange_no` | `got = None` 时读方观察为空；两个分支合成**以 `Trip` 为直接前提**的单次交换安全定理 | 上一条 ＋ `SDCore.boundary_no_smuggling` |
| HS172 | `WriteSpan` | 客户端自己的账：它发出的第 `i` 条请求占它写出的那条流的 `[a, b)` | `HFClientConn.client_texts` ＋ `HFSeq.Texts` |
| HS173 | `ReadSpan` | 服务端自己的账：第 `i` 条日志记录之前它已消费 `a` 字节，这次读到 `b` 停下 | `HFSeq.Sequence` 在它自己的日志上 ＋ 它自己的余量 |
| HS174 | `conn_span_sent`、`conn_write_span` | 取走了请求的日志记录，在客户端那里的同一位置有一条请求；客户端每条请求也都有写入区间 | `HFConn.conn_requests`、`HFMulti.texts_nth` |
| HS175 | `sequence_reading_det`、`conn_span_match` | 同一位置的两个区间**相等**（不是假设） | `HFMulti.conn_request_text` ＋ `HFOctets.req_one_cut`，`sequence_reading_det` 用来钉死服务端的切分 |
| HS176 | `ncut`、`texts_ncut`、`texts_ncut_lt`、`texts_ncut_mono`、`took_ix`、`conn_w`、`conn_r`、`conn_obs` | 运行的 SD 1.0 观察。切点 `ncut` 是**流自身的函数**：用规范自己的读方在流上连读 `n` 次，所以观察里没有任何既定区间 | `Main.spec_complete`（`Req` ⇒ `spec` 接受，故切点可算） |
| HS175/HS176 | `conn_write_at`、`conn_read_at` | 两端**实际**的区间就是 `ncut` 的切点 | HS175 ＋ `texts_ncut` |
| HS177 | `conn_obs_si` | 该观察满足 `StructIntegrity`，读方消息 `Exclusive` | 读方下标来自 `took_ix`（互不相同），`ncut` 在 `[0, 请求数]` 上严格单调 |
| HS178 | `hs_conn_no` | `∀ c d k s, JRun c d jfresh (k, s) → ¬ ChainSmuggling (conn_obs k s) 0` | HS177 ＋ `SDCore.boundary_no_smuggling` |
| HS179 | `gu_octets`、`ncut_one`、`two_stream`、`ncut_two_1`、`ncut_two_2`、`hs_conn_nonvacuous` | 非空见证：`HFMultiEx.two_done` 的两条流水线 GET（都被读走、都被答复）给出两条写方消息与两条读方消息，区间恰为流的两半 | `HFMulti.steady_run` 把 `Steady` 变成 `JRun` |
| HS180 | `hs_conn_final`、`conn_obs_refused` | 本轮结论的汇总；并明说被拒绝的记录在载体里不是读方消息 | 以上各条 |

## 2. 这一轮前提里到底有什么

`hs_conn_no` 的前提只有 `JRun c d jfresh (k, s)`。具体说：

- **没有** `gexec`：不再把若干次交换重新组合成 HS 的执行域；
- **没有** `Steady`、`Framings`：请求方向不需要它们（按 HS-F82 的提示，只有 `HFMulti.conn_exchange` 需要，而 `conn_request_text` 直接以 `JRun` 为前提）。HS179 的见证用了 `two_done` 里的 `Steady`，但那只是为了拿到一个具体的 `JRun`；
- **没有** `HopSI`、`Exclusive`、读写边界相等这三类假设：它们都在结论一侧；
- **没有**对观察的选择：`conn_obs k s` 是 `k` 与 `s` 的函数，切点由规范自己的读方在客户端写出的流上算出。

**读方消息是什么**：服务端日志里 `Took q'` 的那些位置，区间是它为这条请求实际消费的字节（`conn_read_at`）。**写方消息是什么**：客户端 `c_sent` 里的每条请求，区间是它写出的字节（`conn_write_at`）。两者在同一位置相等是 HS175。

## 2.5 本轮整改（HS-F83–F86）

| 整改 | 做法 | 结果 |
| --- | --- | --- |
| **HS-F83** | `HFClientConn.K_start` 在实际写出之前就把请求放进 `c_sent`，`c_out` 是已写出的字节、`c_left` 是尚待写出的。所以把三个位置分开登记：`Started`（已开始）、`Written`（文本已完整写出）、`Taken`（服务端已取走） | `conn_read_arrived`：被取走的请求终点不超过 `length (s_all s)`；`conn_read_written`：因而不超过 `length (c_out k)`（用 `conn_ends` 的 `Begins (s_all s) (c_out k)`），即 `Taken s i → Written k i`；`conn_obs_out` 只保留 `Written` 的写方消息，`conn_obs_out_si`、`hs_conn_out_no` 在它上面重证同一性质；`conn_started_not_written` 是一个只走了一步 `K_start` 的运行，第 0 条请求已开始、未写出、未被读走，`conn_obs` 保留它而 `conn_obs_out` 丢掉它——三个位置互不相同有见证 |
| **HS-F84** | `Trip` 的 `t_up` 只说服务端持有的是客户端写出字节的一个开头。按 `app_eq_app` 分两种情形：持有超过这条请求时用原来的边界定理，停在请求内部时用 `HFDuplex.trip_cut_request`（它给出 `got = None` 且取不走任何请求） | `HSTrip.hs_trip_no`：前提只有 `Trip` 与 `TripObs`，不再要求 `xq = u ++ b`。HS-F80 至此闭合 |
| **HS-F85** | 关闭只改 `c_mode`，所以把关闭后的状态写出来与关闭前比较（上游事实是 `HFMultiEx.two_closed`） | `hs_conn_closed`：`KStep cl2 two_k two_k_closed`、关闭后的 `JRun` 可达、`c_mode = MClosed`、两条请求的应答记录不变、关闭前后 `conn_obs` 与 `conn_obs_out` 相等、关闭后仍然没有链式走私 |
| **HS-F86** | 响应盲性不再引用旧观察上的 `HSBridge.npi_response_blind`，改由新观察自身的定义说明 | `conn_obs_response_blind`：服务端状态的每个响应字段任意改动，hop 不变；`conn_obs_got_blind`：客户端已读到的响应任意改动，hop 不变。两条都按定义成立。另外同步更新了 `docs/hs-iv-e-v1.md` 里仍保留的旧推测 |

关于 HS-F83 要说准的一点：这不推翻 `hs_conn_no`。原来的观察里也只有**已被读走**的请求才会成为读方消息，而 `conn_read_written` 正是证明这些请求的字节必然已经写出；新增的 `conn_obs_out` 把写方一侧也收紧到实际写出的请求，两种观察上的结论相同。

## 3. HS-F81：引用 SD-II 的门槛不止 HS-D6c

评审指出 HS-D6c 并不是唯一缺口，本轮据此改写登记：`H1Joint.H1Exec u` 有三项准入条件，加上「HF 的执行与 `h1run` 的实际观察对应」这第四项，缺一不可。

| 门槛 | 内容 | 本轮状态 |
| --- | --- | --- |
| HS-D6c | `ReqFwdDev.qw_ok_ctl`（`Forall qw_ok_ctl (h_ws u)`）与 HF 发送方类没有对应 | **OPEN**，不变 |
| HS-D6e | `rfaithful (h_rd u)`：读方忠实性，HF 的 `ServerSays`／`Sequence` 里没有对应物 | **OPEN**（本轮新登记） |
| HS-D6f | `answers_f (h_eof u) (h_serve u)`：应答函数的条件，属响应方向 | **OPEN**（本轮新登记） |
| HS-D6g | HF 的连接执行与 `h1run` 的观察对应 | **OPEN**（本轮新登记） |

所以即使 HS-D6c 解决，`SJJoint.sh1_h1` 也不能自动套用。按评审意见，下一阶段优先考虑 `SKHist.core_h1` 的 `DCore`，不把 `SH1` 的全部策略义务引入 HTTP 标准本身的安全证明。

## 4. HS-F82：上游状态

HF-III-C（#653）、HF-III-D（#657）、SD-II-K（#656）都已合入 main，本轮直接复用：`HFConn.conn_requests`（HS174）、`HFConn.conn_split`（HS173、HS175）、`HFMulti.conn_request_text`（HS175）、`HFMulti.texts_nth`／`texts_unique`（HS174、HS176）、`HFMulti.steady_run`（HS179）。`HFMulti.conn_exchange` 与 `conn_responses` 需要 `Steady` 与 `Framings`，属响应方向，本轮没有用。

## 5. 本轮没有做的事

- 没有把响应放进载体：`conn_obs` 的读方消息只有服务端读走的请求（`HSBridge.npi_response_blind` 仍然适用）；
- 没有给「消耗了字节但没有取走请求」的拒绝记账：`conn_obs_refused` 只是明说它不是读方消息；
- 没有碰代理改写（`k_proxy` 为真时的转发语义）与多连接；
- 没有引用 SD-II 的 `SJJoint.sh1_h1`、`SIChk.hx_wf`、`SHAuth.h1_live`（门槛见第 3 节）；
- 没有把 `HFMulti.conn_exchange`／`conn_responses` 用于任何结论。

## 6. 未解决问题登记

编号接着 HS-O33 往下排。HS-O31 本轮因 HS-F79 整改而**关闭**（`reader_compliant_iff` 给出等价，先前「接收方很可能严格更宽」的推测撤回）。HS-O30 与 HS-O32 因 HS178 而**关闭**（连接层的组合与交换之间的边界都由 `conn_obs` 给出）。

- **HS-O34**：拒绝（`Refused`）消费的字节没有进入载体。一个拒绝可能读走若干字节，`conn_obs` 既不把它当读方消息，也不声称那些字节属于别人；要完整记账需要把 `HFSeq.PassedBy` 的字节数接进来。
- **HS-O35**：代理（`k_proxy d = true`）转发时改写报文的语义没有碰。本轮的结论对 `k_proxy` 取值无关，但载体只看入口流，不看转发出去的流。
- **HS-O36**：多连接。`conn_obs` 的载体是**一条**连接上的字节偏移；两条连接之间的关系（同一请求被转发到上游的另一条连接）还没有载体。
- **HS-O37**：响应方向仍然为空（与 HS-D5、HS-O33 是同一件事），但现在有了更具体的落点：`HFMulti.conn_responses` 以 `Steady` ＋ `Framings` 为前提，可作为下一轮响应载体的入口。

## 7. 复现

```
nix develop --command bash -c 'dune build theories/HSJoint.vo'
nix develop --command bash -c 'scripts/check-hs.sh'
```

## 8. 关于 RFC 条文

本会话的网络白名单不含 RFC 原文站点，本轮**没有**独立抓取过 RFC 9110／9112 的条文。文中提到的条款号沿用项目既有文件里的标注。
