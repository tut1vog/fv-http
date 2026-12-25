# HTTP 标准安全性 HS-IV-E（HS165–HS170）：把协议线的执行关系放进安全定理的前提

HS-IV-D 借来的是协议线**描述**一次客户端写入的方式。本轮把协议线的**执行关系**放进前提：`HFDuplex.Trip`（一次交换：客户端的字节、服务端的读与写、客户端的读）与 `HFServerRead.ServerSays`（服务端可以从一条流里取走什么），结论仍是 HS 的——没有 SD 1.0 链式走私。

范围仍然只做**单次交换**。多次交换的应答、持久连接生命周期、响应归属、Expect 时序与代理都没有碰；连接那一层等 HF-III-C（#653）验收后直接复用，不自建连接执行模型。

Rocq 改动：新增 `theories/HSTrip.v`（15 条结果）。HS 十九个文件<!-- hs-count: HSBridge HSConn HSCons HSDomain HSExec HSHead HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRel HSResp HSSend HSSpec HSTrip = 556 -->共有 556 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
在本轮给出的域上**是**：每条写入都是一次形式化交换（`Trip`）的客户端一侧，每个接收方的答复都有一次形式化服务端读（`ServerSays`）作后盾——在这样的执行里没有 SD 1.0 链式走私（`HSTrip.hs_hf_no`，非空见证 `HSTrip.hs_hf_nonvacuous`）。对「完整的形式化 HTTP/1.1」**仍然 OPEN**：这一条只管单次交换的收发关系，不管连接。

**问二：如果不能，需要补充什么条件？**
缺的是连接那一层的协议语义：一条连接上多次交换的应答、持久连接的生命周期、哪条响应属于哪条请求。HF-III-C 正在做，本轮不自建。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查 556 条结果都闭合在全局上下文中（无公理、无 `Admitted`），并核对 HS 导入闭包里的 266 个模块都在 `origin/main`。

**问四：原始命题是否已经回答？**
没有。但本轮是方向上的一步：安全定理的执行前提里**第一次**出现协议线自己的执行关系，而不是 HS 自建的发送方记录。仍然属于 HS 的，是**组合方式**（见第 2 节）。

## 1. 本轮的正式结果

| 编号 | 名字 | 陈述 | 依据 |
| --- | --- | --- | --- |
| HS165 | `TripSent`、`trip_sent_octets`、`octets_trip_sent`、`trip_sent_iff` | 一次 `Trip` 里客户端发出的字节，正好就是 `HSOct.OctetSender` 那个类 | 一个方向是 `Trip` 的 `t_sent` 字段；另一个方向是 `HFDuplex.trip_full`，它为任意这样的字节造出一次完整交换 |
| HS166 | `server_says_allowed` | 形式化服务端取走的每条请求，都是 HS 接收方条件允许的一次接受 | `HFServerRead.server_reads` 给出 `ReqOctets lenient_req`，`Catalogue.every_profile_rfc` 与 `Ambiguity.allowed_accept_iff` 把它变成 `Allowed` |
| HS166 | `ServerBacked`、`server_backed_compliant` | 每个答复都有一次 `ServerSays` 读作后盾的接收方满足 `HSDomain.ReaderCompliant` | 上一条逐点套用 |
| HS167 | `one_hop`、`trip_cut_exact` | 服务端拿到了整条请求并取走它时，它消费掉的字节数**恰好**等于客户端发出的字节数 | `HFDuplex.trip_request`（它本身来自 `HFOctets.req_one_cut`） |
| HS168 | `trip_boundary` | 由这次交换造出的 SD 1.0 载体满足 `HopSI` 与 `Exclusive`，因而没有链式走私 | HS167 ＋ `SDCore.boundary_no_smuggling` |
| HS168 | `trip_no_read` | 另一种情形：只拿到一部分报文的服务端取不走任何请求，载体里根本没有接收方报文 | `HFDuplex.trip_cut_request` |
| HS169 | `HFCompliant`、`hs_hf_no`、`hs_hf_not_yes` | 前提里只出现协议线关系的 HS 定理：每条写入是一次 `Trip` 的客户端一侧，接收方由 `ServerSays` 支撑 | HS165 ＋ HS166 ＋ `HSOct.hs_octet_no` |
| HS170 | `spec_server_backed`、`hs_hf_nonvacuous` | 域非空：RFC 读方 `be_spec lenient_req` 的每个接受都是一次 `lenient_req` 读，所以它被 `ServerSays` 支撑；两条报文的执行里读方消息恰为 2，且没有链式走私 | `Main.spec_accept` ＋ ServerSays 的读构造子 |

## 2. 前提里出现的是什么，不是什么

这一节是本轮最容易被读过头的地方。

**已经是协议线的**：发送方条件（`Trip` 的 `t_sent`，即 `ReqOctets strict`）、接收方每次接受的来源（`ServerSays` 的读）、单次交换的边界（`trip_request`）。

**仍然是 HS 自己的**：**组合方式**。`Trip` 只管一次交换；而「若干条写入排成一个列表」「接收方是一个从流到结果的函数」「观察由 `HSMain.gobs` 给出」这三件事都还是 `HSMain.gexec` 的。所以 `hs_hf_no` 的准确读法是：*在 HS 的组合模型里，每一个零件都由协议线的关系给出时，没有链式走私*。它**不是**「形式化 HTTP 协议的任意执行都没有走私」。

**HS165 的内容要说准**：`trip_sent_iff` 是一个等价，但它成立的原因是 `trip_full`——协议线为任意严格请求字节都造得出一次完整交换。所以这条等价说明的是**接过来没有损失**（发送方条件没有被偷偷放宽或收紧），而不是「协议对客户端施加了额外约束」。

**HS166 只有一个方向**（本轮写法，已在 HS-IV-F 更正）：当时只证了 `ServerBacked ⇒ ReaderCompliant`，并推测 `ReaderCompliant` 大概率严格更宽。**这个推测是错的**：HS-IV-F 的 `HSTrip.reader_compliant_server_backed` 证明了反方向，因而 `HSTrip.reader_compliant_iff` 给出等价 `ReaderCompliant be ⟺ ServerBacked lim lv e be`（对任意限额、级别与结束状态），`HSTrip.hf_compliant_iff` 进一步给出 `HFCompliant t ⟺ GCompliant OctetSender t`。所以本轮（HS-IV-E）的真正贡献是**定义对应**，执行域的覆盖范围与 HS-IV-D 相同；把执行关系真正换成协议线的连接模型是 HS-IV-F 做的。

## 3. HS-D 登记的更新

| 编号 | 本轮状态 | 变化 |
| --- | --- | --- |
| HS-D6a | 已证（HS-IV-D） | 不变 |
| HS-D6b | 部分可判定（HS-IV-D） | 不变 |
| HS-D6c | **OPEN**：SD-II 的 `ReqFwdDev.qw_ok_ctl` 与 HF 发送方类仍无对应 | 不变。`H1Joint.H1Exec` 要的正是 `Forall qw_ok_ctl`，所以 `SJJoint.sh1_h1` 对 HS 的门槛还是这一条 |
| HS-D6d | **已接入**：`HSTrip.TripSent` 直接从 `HFDuplex.Trip` 的记录里取出发送方条件，`HSTrip.trip_sent_iff` 给出它与 `OctetSender` 的等价 | 从「尚未正式接入」改为「单次交换已接入」 |
| HS-D3 | 仍不可引用 | 不变，等 HF-III-C |
| HS-D4 | `HFAssoc.Answers` 已经在 `Trip` 的 `t_reads` 字段里出现，但 HS 没有用它；响应归属仍未接入 | 不变 |
| HS-D5 | 单次交换具备（`Trip` 两个方向都是字节），HS 的观察仍只看请求方向 | 不变 |

## 4. 本轮没有做的事

- 没有自建连接执行模型，也没有把 `gexec` 的一串写入解释成一条连接上的多次交换；
- 没有用 `Trip` 的 `t_reads`（`Answers`）做任何响应方向的结论；
- 没有证 `ReaderCompliant ⇒ ServerSays`（见 HS-O31）；
- 没有引用 SD-II 的 `SJJoint.sh1_h1`、`SIChk.hx_wf`、`SHAuth.h1_live`（门槛是 HS-D6c）；
- 没有碰 Expect 时序与代理。

## 5. 未解决问题登记

编号接着 HS-O29 往下排。

- **HS-O30**（**已关闭，HS-IV-F，限请求方向**）：`HSJoint.hs_conn_no` 以 `HFConn.JRun` 为唯一前提，不再经 `gexec` 组合。关闭的范围只到**一条连接的请求方向**；响应方向另记在 HS-O37。
- **HS-O31**（**已关闭，HS-IV-F**）：`ReaderCompliant ⇒ ServerBacked` 已经证明（`HSTrip.reader_compliant_server_backed`），两者等价，「大概率严格更宽」的推测撤回。
- **HS-O32**（**已关闭，HS-IV-F，限请求方向**）：连接上多次交换之间的边界由 `HSJoint.conn_obs` 给出，`HSJoint.conn_span_match` 证明两端区间相等。同样只到请求方向。
- **HS-O33**：HS 的观察只看请求方向。`Trip` 的下行字节（`t_down`、`t_reads`）在 HS 的任何载体里都还没有位置（与 HS-D5 是同一件事）。HS-IV-F 起，新观察不含响应数据这一点由它**自身的定义**证明（`HSJoint.conn_obs_response_blind`、`HSJoint.conn_obs_got_blind`），不再借用旧观察上的 `HSBridge.npi_response_blind`。

## 6. 复现

```
nix develop --command bash -c 'dune build theories/HSTrip.vo'
nix develop --command bash -c 'scripts/check-hs.sh'
```

## 7. 关于 RFC 条文

本会话的网络白名单不含 RFC 原文站点，本轮**没有**独立抓取过 RFC 9110／9112 的条文。文中提到的条款号沿用项目既有文件里的标注。
