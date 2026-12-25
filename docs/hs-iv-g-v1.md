# HTTP 标准安全性 HS-IV-G（HS182–HS190）：连接执行上的响应归属，以及 `Steady`、`Framings` 的去留

HS-IV-F 在请求方向给出了无条件的肯定答案：对协议线连接语义的任意一次运行 `HFConn.JRun`，服务端读走的请求满足 SD 1.0 的边界完整性，不需要任何附加安全条件。本轮问同一个问题的另一半：**客户端算在第 `i` 条请求头上的响应，是不是服务端为第 `i` 条记录写出的响应？**

答案是二值的，但要分两种运行来说：

- **服务端没有拒绝过任何记录的运行：YES，只凭 `JRun`。** `HFMulti.Steady` 与 `HFMulti.Framings` 这两个上游前提在这类运行上都是**定理**而不是前提（`HSAnswer.jrun_steady`、`HSAnswer.framings_no_refusal`），因此归属性质由运行本身给出（`HSAnswer.jrun_attrib`）。
- **含拒绝的运行：OPEN。** 缺口被精确定位在拒绝这条路径上：一次拒绝既可能记下与客户端不一致的方法（`Framings` 失效的地方），也可能在没有取走请求的情况下消费字节（`Steady` 所界定的计数可能被突破）。两者都给出了**状态级**见证，但是否有 `JRun` 能到达这些状态，本轮没有证（HS-O38、HS-O39）。

Rocq 改动：新增 `theories/HSAnswer.v`（22 条结果）。HS 二十一个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRel HSResp HSSend HSSpec HSTrip = 623 -->共有 623 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
请求方向在一条连接上**是**（HS-IV-F，`HSJoint.hs_conn_no`，与本轮无关地对**所有**运行成立，见 `HSAnswer.hs_conn_request_any`）。响应归属在**没有拒绝的运行**上也**是**（`HSAnswer.jrun_attrib`）；含拒绝的运行**OPEN**。

**问二：如果不能，需要补充什么条件？**
目前已证的充分条件有两组：上游的 `Steady ∧ Framings`（`HSAnswer.resp_attrib_steady`），以及「这次运行里服务端没有拒绝过任何记录」（`HSAnswer.jrun_attrib`）。两组都**没有**被证明是必要的，而且第二组严格强于 `Framings` 所需（`HSAnswer.framings_without_no_refusal`：方法一致的拒绝照样满足 `Framings`）。要把含拒绝的运行也判下来，缺的是拒绝路径上的字节与方法记账，不是新的安全假设。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查 623 条结果都闭合在全局上下文中（无公理、无 `Admitted`），并核对 HS 导入闭包里的 278 个模块都在 `origin/main`。

**问四：原始命题是否已经回答？**
没有。但两个方向现在各有一个可以独立陈述的结论，而且用的是两套互不依赖的表示（第 2 节）。

## 1. 本轮的正式结果

| 编号 | 名字 | 陈述 | 依据 |
| --- | --- | --- | --- |
| HS182 | `conn_said`、`conn_reply`、`conn_got` | 两端的响应记录都从运行本身取出：服务端已答复的记录、它们的响应列表与字节（`Replies`），客户端读到的每条响应归在哪条请求名下 | `HFServerConn.server_replies`、`server_reply`、`HFClientConn.client_owner` |
| HS183 | `RespSent`、`RespRead`、`RespAttrib`、`RespExact` | 归属的两种问法：客户端算在第 `i` 条请求头上的每条响应，都是服务端为第 `i` 条记录写的（`RespAttrib`）；对已读到最终响应的请求，两边的列表逐条对应（`RespExact`） | 定义，只读 `s_said` 与 `c_got` |
| HS183 | `resp_attrib_octet_blind` | 这个表示里没有请求字节：两端的请求流与服务端输入任意改动，归属命题不变 | 按定义成立 |
| HS184 | `resp_waiting_interim` | 还没读到最终响应的请求，名下只有临时响应 | `HFClientConn.KInv` 的 `ki_final` |
| HS184 | `resp_closed_no_answer` | 写侧不再打开以后，服务端不再归属任何响应（`W_answer`、`W_switch` 都要求 `s_write = WOpen`） | 对 `SStep` 逐构造子 |
| HS185 | `resp_attrib_steady` | 在上游的两个前提下，`RespAttrib` 与 `RespExact` 都成立 | `HFMulti.conn_responses` |
| HS186 | `conn_log_sent`、`conn_done_sent` | 没有拒绝时，服务端的记录条数不超过客户端发出的请求数，已答复条数也不超过 | `HFConn.conn_requests`（每条 `Took` 在客户端同一位置有请求）＋ `HFMulti.said_done`、`replies_length` |
| HS186 | `sstep_log`、`jstep_log`、`no_refusal_grows`、`jrun_steady_run`、`jrun_steady` | 记录只增不减，所以末状态没有拒绝蕴涵整条运行都没有拒绝；于是 `Steady` 在这类运行上是定理 | 上一条 ＋ 对 `SStep` 逐构造子（只有 `W_take` 追加记录） |
| HS187 | `framings_no_refusal` | `Framings` 只约束被拒绝的记录，所以没有拒绝的运行自动满足它 | 按定义成立 |
| HS188 | `jrun_attrib` | **只以 `JRun` 和「没有拒绝」为前提**的响应归属定理 | HS185 ＋ HS186 ＋ HS187 |
| HS188 | `resp_attrib_two` | 非空见证：两条流水线 GET 的运行满足结论，而且这条结论是经 `JRun` 得到的，没有引用上游的 `Steady`、`Framings` | `HFMultiEx.two_done` 只用来提供那条运行 |
| HS189 | `framings_without_no_refusal` | 「没有拒绝」严格强于 `Framings` 所需：方法一致的拒绝也满足 `Framings` | 具体状态 |
| HS189 | `framings_can_fail`、`log_can_outrun_sent` | 拒绝正是两个条件可能失效的地方：记下的方法可以与客户端的不一致（`Framings` 失效），记录条数可以超过请求条数（`Steady` 的计数被突破）。**两者都是状态级见证，没有证明有 `JRun` 能到达** | 具体状态 |
| HS190 | `hs_conn_both`、`hs_conn_request_any` | 同一条运行的两个方向并排陈述：请求方向对所有运行成立，响应方向（本轮所证）要求这次运行没有拒绝 | HS-IV-F ＋ HS188 |

## 2. 为什么是两套表示

评审要求响应归属「独立于请求观察」，本轮是这样做的：

| | 请求方向（HS-IV-F） | 响应方向（本轮） |
| --- | --- | --- |
| 载体 | SD 1.0 的字节偏移 hop，`HSJoint.conn_obs` | 两端的响应记录：`s_said` 与 `c_got` |
| 数据来源 | 客户端写出的流、服务端的日志与余量 | 服务端每条记录的响应列表、客户端每条响应的归属下标 |
| 互不依赖 | `HSJoint.conn_obs_response_blind`、`conn_obs_got_blind`：响应字段任意改动，hop 不变 | `HSAnswer.resp_attrib_octet_blind`：请求字节任意改动，归属命题不变 |

要说清楚的一点：响应方向**没有**用 SD 1.0 的字节载体。原因是客户端状态里没有逐条响应的字节区间——`HFClientConn.KInv` 的 `ki_owns` 给出的是「这条响应是用第 `i` 条请求的方法从**某条**流上读出来的」，那条流是存在量化的，没有和连接的字节流绑定。所以本轮的归属是**记录级**的，不是字节级的；字节级的响应载体登记为 HS-O40。

## 3. HS186、HS187：两个前提的协议语义来源

| 前提 | 定义内容 | 协议依据 | 本轮判定 |
| --- | --- | --- | --- |
| `HFMulti.Framings k s` | 对每条被拒绝的记录，服务端记下的方法与客户端那条请求在「是不是 HEAD」上一致 | RFC 9112 §6.3：对 HEAD 的响应没有正文，所以两端对 HEAD 与否的判断不一致时，响应分帧就会分歧 | 只约束拒绝；无拒绝的运行自动满足（`framings_no_refusal`）。它是**两端记录的一致性条件**，不是安全条件 |
| `HFMulti.Steady c d b` | 运行的每一步都满足 `s_done ≤ length (c_sent)`：服务端答复过的记录数不超过客户端发出的请求数 | RFC 9112 §9.2、§9.3：响应按请求的顺序归属，服务端不应答复没有收到的请求 | 服务端自身的 `s_done ≤ length (s_log)` 来自它自己的不变量；多出来的那一半在无拒绝时由 `HFConn.conn_requests` 给出（`conn_done_sent`），因此也不是前提 |

两条都不是「把结论预设进去」的安全条件，但也都不是协议语义的推论——它们在**含拒绝**的运行上是否成立，取决于拒绝路径的记账方式。

## 4. HS188：这一轮的二值判定

**结论：在服务端没有拒绝过任何记录的运行上，响应归属完整性为 YES，前提只有 `JRun`。**

```coq
Theorem jrun_attrib c d k s : JRun c d jfresh (k, s) -> NoRefusal s ->
  RespAttrib k s /\ RespExact k s.
```

`NoRefusal s` 只说这次运行的服务端日志里没有 `Refused` 记录。它不是安全条件：它不提边界、不提归属，只说服务端走的是「取走请求并答复」这条路。而且它对末状态陈述即可——记录只增不减，所以末状态没有拒绝蕴涵整条运行都没有（`no_refusal_grows`、`jstep_log`）。

**含拒绝的运行仍然 OPEN。** 本轮没有证明它不成立，也没有证明它成立；给出的是缺口的位置（第 5 节）。

## 5. HS189：已证的充分条件与没有证的必要性

已证的充分条件：

1. `Steady ∧ Framings`（上游，`resp_attrib_steady`）。
2. 这次运行没有拒绝（`jrun_attrib`）。

没有证的：

- **必要性**：两组条件都没有被证明是必要的。`framings_without_no_refusal` 已经说明第二组严格强于 `Framings` 所需，所以「必须没有拒绝」肯定不是必要条件。
- **可达性**：`framings_can_fail`（拒绝记下的方法与客户端不一致）与 `log_can_outrun_sent`（记录条数超过请求条数）都是**状态级**见证，构造出来的是满足类型的状态，不是 `JRun` 的可达状态。是否可达分别登记为 HS-O38 与 HS-O39。这一条必须写明：它们**不是**走私见证，只是说明两个条件的约束点在哪里。

## 6. HS190：与 DCore 的对应范围

本轮与 SD-II 的 `SKHist.core_h1`（`DCore` = R1o ∧ Authorized ∧ R3sem ∧ R7j ∧ Bind）**没有**建立任何对应。`RespAttrib` 不是 `DCore` 的任何一条合取项。HS-F81 登记的四条门槛原样保留，其中与响应方向直接相关的是 `answers_f`（HS-D6f）与「HF 执行与 `h1run` 观察的对应」（HS-D6g）；本轮提供的是其中一块原料——服务端每条记录的响应列表可以从运行里取出（`conn_said`、`conn_reply`）——但没有映射。

## 7. 本轮没有做的事

- 没有给响应方向建字节级载体（HS-O40）；
- 没有碰含拒绝的运行，也没有尝试证明它不成立；
- 没有用 `HFMulti.conn_exchange`（它同样要 `Steady` 与 `Framings`，而且还要请求方向的数据，与本轮「两套表示互不依赖」的做法冲突）；
- 没有改动 SD 1.0、HF 与 SD-II 的任何定义；
- 没有碰代理改写、多连接、HTTP/2 与 HTTP/3。

## 8. 未解决问题登记

编号接着 HS-O37 往下排。

- **HS-O38**：是否存在一条 `JRun`，其服务端拒绝记下的方法与客户端那条请求在 HEAD 与否上不一致（`Framings` 失效）。本轮只给出状态级见证。
- **HS-O39**：是否存在一条 `JRun`，其服务端记录条数超过客户端发出的请求条数（`Steady` 的计数被突破）。`HFSeq.Q_pass` 允许一次拒绝消费字节而不取走请求，所以结构上有可能；本轮没有构造出运行。
- **HS-O40**：响应方向还没有字节级载体。客户端状态里没有逐条响应的字节区间（`ki_owns` 的流是存在量化的），所以 SD 1.0 的字节 hop 目前只能用在请求方向。
- **HS-O41**：`Steady` 与 `Framings` 的必要性没有研究：已有证明需要它们，不等于它们对归属完整性是必要的。

## 9. 复现

```
nix develop --command bash -c 'dune build theories/HSAnswer.vo'
nix develop --command bash -c 'scripts/check-hs.sh'
```

## 10. 关于 RFC 条文

本会话的网络白名单不含 RFC 原文站点，本轮**没有**独立抓取过 RFC 9110／9112 的条文。文中提到的条款号沿用项目既有文件里的标注。
