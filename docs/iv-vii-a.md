# IV-VII-A 与 IV-VII-B：HAProxy 的头部读取、连接复用与多请求执行（IV291–IV310）

IV-VI 留下两条 HAProxy 的开放义务：头部读取与参考读法一致（IV-O190-1），以及复用连接时的状态与剩余字节（IV-O205-1）。本轮把两条都换成更小、更具体的前提，并给出同一连接上**任意多个**请求的内容、消费位置与连续性。

**结论：**

```text
HeadMain.mach_reads          标签机完成的头部调用，读法与参考函数相同
  mcfg_ok g ∧ CcRead ∧ PostRead ⟹ HeadReads (mach_stages g P)

HapReuse.reuse_derived       HReuse 由代码路径推出
  请求的运行 ∧ At c w ∧ Next c d e c' ∧ At c' w' ⟹ HReuse

HapMany.hap_conn             任意多个请求
  Conn（一条连接的执行）∧ 客户端写出 ser q1, …, ser qn, 其后任意
    ⟹ 收到的字节 = ser q1 ++ … ++ ser qn ++ 缓冲区剩余
     ∧ 第 i 个请求保存的内容与 qi 对应
     ∧ HS 有一条执行，第 i 次提交恰好是第 i 次写出
```

**适用范围。** HAProxy 作为前端读取客户端的请求；方法不是 CONNECT；没有 Transfer-Encoding；头部没有在分段到达时被就地改写；给定的执行中，最后一个请求也已完成。这不是关于任意 C 执行的定理，剩余前提见 [IV310](#iv310)。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - 粗粒度的 `HeadRead` 已分解（IV-O190-1 关闭）。上层定理的**接口前提**是更弱的 `HeadReads`；标签机满足它是定理，条件是字段值函数与解析后检查各自的合同（`CcRead`、`PostRead`）。两者的结合是跨构建对接，见 [IV295](#iv295)。
   - `HReuse` 不再是前提。它由三个 C 函数的行为与一条路径推出。
   - 不再假设“每个请求都已完整收到”。请求完成就意味着它已完整收到（`LifeHS.hap_whole`）。
   - `QuietOk` 在标签机上本来就是定理（`MachCatch.mach_quiet_ok`），现在明确引用。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV310](#iv310)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在上述条件下，HAProxy 按 RFC 9112 §6.3 由 `Content-Length`（或没有正文）确定每个请求的结束位置，并按 §9.3 在同一持久连接上从该位置开始读取下一个请求：没有跳过字节，也没有重复读取。

<a id="iv291"></a>
## IV291：已有证据的盘点

| 对象 | 本轮之前 | 工具链 |
| --- | --- | --- |
| `h1_headers_to_hdr_list` 的一次执行结束于标签机所说的状态（H8e） | C 证明，以五个被调函数的合同为前提 | CompCert Clight |
| 标签机是实现语义的头部与 trailer 阶段（H8k3、H8k9、H8k11） | 机器证明 | 同上 |
| 正文函数、chunk size 行、非空的 `Content-Length` 值（H8a、H8c、H8d、H8g） | C 证明 | VST |
| `h1_process_demux` 的调用者语义 `DStep`（H8k10） | 语义已证；C 循环就是这个语义靠阅读（H8k4） | Rocq |
| 请求与 HF 对应（`HapHF.hap_same`） | 条件定理，前提 `HeadRead` | Rocq |
| 两个请求（`ConnHS.hap_two`） | 条件定理，前提 `HeadRead`、`HReuse` | Rocq |
| `Connection` 与版本决定是否保持连接，与 RFC 9112 §9.3 一致（`theories/HapConn.v` 的 `hap_keep_rfc`、`hap_req_close`） | 已证，对象是参考读法 `HapReq`，不是标签机的标志位 | Rocq |
| `h1s_destroy`、`h1s_new`、`h1m_init_req`、空闲时的 `h1_recv` | 没有函数模型，只有源码定位（S06、S34、S35） | 无 |

<a id="iv292"></a>
## IV292–IV293：三个条件的分解

**`HeadRead`** 原来的陈述是“完成的头部调用如 `head_dec` 所说”。它分解为六部分：

| 部分 | 内容 | 现状 |
| --- | --- | --- |
| 1 | 请求行切分为方法、target、版本 | 已证，无额外条件 |
| 2 | 字段行切分、折行与名称 | 已证 |
| 3 | `Transfer-Encoding`、`Content-Length`、`Connection`、`Upgrade`、`Host` 的字段值 | 已证，条件 `CcRead` |
| 4 | authority 与 `Host` 的比较（`uri_check`） | 已证，**CONNECT 除外** |
| 5 | 解析后的版本与方法检查 | 已证，条件 `PostRead` |
| 6 | 正文的开始状态与长度 | 已证 |

原陈述对标签机**过强**，有反例：对 `CONNECT a:443` 与 `Host: a:443`，标签机保存 `Host: a`，参考函数保留原值（`HeadCon.connect_differs`）。所以新的陈述 `HeadSpec.HeadReads` 只对 CONNECT 以外的方法给出完整读法。另一项限制是头部不超过 `2^31 - 1` 字节，因为 C 代码用 `int` 计数；`HapCap.head_within` 证明头部长度不超过缓冲区上限，因此使用时只需要对缓冲区大小的要求。

**`QuietOk`** 说没有改写过缓冲区的等待之后，完成的调用等于从头解析一次。它在标签机上是定理，没有前提。“没有改写”本身仍是执行的限制，不能去掉：`MachIncWit.rewritten` 是有改写的运行。

**`HReuse`** 分解为：

| 部分 | 来源 |
| --- | --- |
| 请求已完成 | `h1s_destroy` 的条件 `req.state == H1_MSG_DONE` |
| 对端没有关闭 | 同一条件中的 `H1C_F_EOS` |
| 最后一次调用已返回 | 多走一次没有效果的调用（`done_blocks`） |
| 剩余字节不变，等待期间到达的字节接在后面 | `h1s_destroy` 不写 `ibuf`，`h1_recv` 只追加（`HapNext.idle_buf`） |
| 新请求从初始状态开始 | `h1s_new`、`h1m_init_req` 对每个字段赋值（`HapNext.next_start`） |

<a id="iv294"></a>
## IV294：缺失的最小函数合同

| 编号 | 函数 | 需要的内容 | 用在 |
| --- | --- | --- | --- |
| H8k1（`CcRead`） | `h1_parse_xfer_enc_header`、`http_parse_cont_len_header`、`h1_parse_connection_header`、`h1_parse_upgrade_header`、`http_authority_has_forbidden_char` | 成功时与参考函数的结果相同。非空的 `Content-Length` 值已有 VST 证明（H8d），没有接到这里 | IV295 |
| H8f（`PostRead`） | `h1_process_req_vsn`、`h1_postparse_req_hdrs` 与 `h1_handle_headers` 的检查 | 通过的请求满足参考检查；反向不需要 | IV295 |
| **IV-O300-1**（新） | `h1s_destroy`、空闲时的 `h1_recv`、`h1s_new` 与 `h1m_init_req` | 对 `HapNext` 列出的字段，行为如函数模型所写 | IV296–IV298 |
| **IV-O300-2**（新） | `h1_set_cli_conn_mode`、`h1_update_res_conn_value`，以及其他清除 `H1S_F_WANT_KAL` 的位置 | 行为如 `HapMode` 所写 | 只用于 IV306 |
| H8k4、H8k5 | `h1_process_demux` 的循环、恢复调用 | C 执行就是 `DStep`；`At` 读出的字段就是语义的状态 | 全部 |

IV-O300-1 取代 IV-O205-1，IV-O190-1 归入 H8k1 与 H8f。函数模型不提 `HapDemux`，也不提“下一个请求从初始状态开始”；后者是定理。

<a id="iv295"></a>
## IV295：头部读取

`HeadReads` 在证明链中有三种不同的地位（IV-F92）：

| 层次 | `HeadReads` 的地位 | 依据 |
| --- | --- | --- |
| 上层：`HapHF`、`LifeHS`、`HapMany.hap_conn` | **接口前提** `HeadReads (whole0 K C)`，对任意阶段 `C` | 定理陈述 |
| 标签机侧 | **定理**，条件 `mcfg_ok`、`CcRead`、`PostRead` | `HeadMain.mach_reads`、`HeadInc.mach_premises` |
| 两者结合 | **跨构建对接**，不是同一环境中的一条 Rocq 定理 | 两边编译同一份 `HeadSpec.v`、`HapNext.v` |

所以关闭的是原来的粗粒度义务 IV-O190-1；H8k1、H8f 与跨工具链的可信前提继续保留。

`h1/bridge/` 逐阶段比较标签机与参考函数：请求行（`HeadRq`）、字段行（`HeadHd`）、authority（`HeadUri`）、头部末尾（`HeadLast`），最后由 `HeadMain.mach_reads` 合并。分多次到达的版本是 `HeadInc.mach_inc_reads`。

`HeadWit` 用参考函数构造字段值函数，说明 `CcRead`、`PostRead`、`mcfg_ok` 可以同时成立，并给出一个带 `Content-Length` 的 POST 的完成运行（`ref_done`）。它们是函数模型，不是 C 函数满足合同的证据。

标签机与上层定理在两套工具链中构建。两边编译的是同一份源文件 `HeadSpec.v`、`HapNext.v`。把标签机的 `HeadReads` 代入上层定理仍是跨构建的对接，没有在同一个 Rocq 环境中完成。

<a id="iv296"></a>
## IV296–IV298：从一个请求到下一个

`HapNext` 按 3.5.0 源码把路径写成 C 字段上的函数：`h1s_destroy` 决定保留还是关闭；`Idle` 是没有流时的接收；`h1s_new` 建立新流。`At` 说明 `h1c`、`h1s`、`h1m` 的哪些字段对应语义的状态。

- `next_c`：路径保留 `ibuf` 的全部字节，等待期间到达的字节 `d` 接在后面。
- `next_start`：新请求的语义状态**恰好**是初始状态加上这些字节。`At` 从新流的字段读出状态，不是选出来的。
- `reuse_derived`：因此 `HReuse` 成立。`d` 计入前一个请求收到的字节，结论不丢失字节。

**没有覆盖：** `h1s_new` 分配失败（清空缓冲区并结束连接）；剩余字节以 HTTP/2 preface 开头（保持的连接上返回 405）；连接错误；隧道；后端连接；`accept-unsafe-violations-in-http-request`。`Next` 对这些情形不成立，结论不适用。

<a id="iv299"></a>
## IV299：非空见证

两个 POST，正文分别为 `hello`（5 字节）与 `goodbye`（7 字节），各带 `Content-Length`。第二个请求的前 9 个字节随第一个请求到达，一部分在等待期间到达，其余交给新流，切分点落在第二个请求的正文中。

| 见证 | 头部阶段 | 内容 |
| --- | --- | --- |
| `ConnWit.HapC.two_posts` | 参考函数 | `hap_two_next` 的全部前提与结论 |
| `ConnWit.HapC.posts_conn` | 参考函数 | 同一执行作为一条 `Conn`，`hap_conn` 的全部前提与结论 |
| `HeadTwo.two_on_machine` | 标签机 | 标签机上的同类执行，以及它满足的四个阶段前提 |

都是模型中的计算，没有在真实软件上运行。

<a id="iv300"></a>
## IV300：IV-VII-A 小结

上层定理不再使用粗粒度的 `HeadRead`，也不再以 `HReuse` 为前提，没有扩展 C 证明，因此按评审意见在同一轮继续做 IV-VII-B。

<a id="iv301"></a>
## IV301–IV305：任意多个请求

nginx 一侧的结论针对恰好两个请求，因为它的初始化与缓冲区交接分散在多个函数中，每次复用都要给出不同的 C 记录。HAProxy 每次都走同一条路径，所以这里直接对请求数归纳，没有套用 nginx 的证明结构。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV301 | `HapMany.Conn`、`conn_runs` | 一条连接的执行：调用者的步骤、分离、等待、新流，依次重复。每个请求都是一次独立的 `DRun`，从前一个剩余的字节开始 |
| IV302 | `HapHF.hap_ahead`、`LifeHS.hap_whole` | 运行只收到流的一部分也可以比较。完成的请求已经完整收到 |
| IV303 | `hap_conn`，内容 | 第 `i` 个请求的方法、target、版本、正文、Host 与 HAProxy 不改写的字段，与客户端写出的相同（`Holds`） |
| IV304 | `hap_conn`，消费位置 | 收到的字节恰好是各请求依次相接，再加上缓冲区剩余 |
| IV305 | `hap_conn`，连续性 | HS 有一条执行到达最后状态；提交区间依次是客户端的各次写出，`ProcOrigin` 成立 |

`ConnHS.hap_two_next` 是恰好两个请求的版本，也不再要求接收长度的下限。

客户端的划分 `ser q1, …, ser qn` 是给定的写方边界。结论没有说明同一段字节按另一种划分也成立。HS 的执行是存在性结论：HS 中有一条执行连接这些状态，不是 HAProxy 每一步的逐步模拟。

<a id="iv306"></a>
## IV306：读方是否继续读取

`HapMode` 写出 `H1S_F_WANT_KAL` 的变化：`h1s_new` 设置它，此后的代码只会清除它。读取下一个请求因此有明确的必要条件（`HapMode.goes_on`、`HapMany.conn_allowed`）：

| 条件 | 代码中的来源 |
| --- | --- |
| 请求已读到末尾，对端没有关闭 | `h1s_destroy` |
| 请求为 HTTP/1.1 或带 `keep-alive`，并且没有 `close` | `h1_set_cli_conn_mode`，读完头部时 |
| 发给客户端的每个响应头部都有确定的长度、没有 `close`，也没有切换为隧道 | 同一函数，写出响应头部时 |
| 响应已写完 | `h1s_destroy` |

其中请求与响应两行都是对**给定的历史** `History s h` 而言的，见下面的缺口。

- **反过来的结论（`stops`，IV-F91）：** 给定 `At`、`History`，如果其中一项不满足，则**不存在模型中的 `Next`**，也就是没有一条由 `HapNext` 描述的路径从这个状态走到新的流。它没有说明真实程序此后的全部行为，也不涉及 `Next` 之外的路径，例如隧道与协议升级。
- **必要而不充分（`stops_unsaid`）：** 存在一段模式变化：请求与响应都允许继续，响应也没有说 `close`，最后的模式却是关闭。这是**模式函数层**的见证，不是一条连接的执行。它说明模型中响应里可观察的信号不能决定读方是否继续读取。

**`History` 的存在性（IV-F90，义务 IV-O310-1）。** `conn_allowed` 的结论是“对每个满足 `History s h` 的 `h`”，而 `Conn` 的构造没有要求这样的 `h` 存在。如果某次复用没有对应的历史，关于请求标志与响应的结论就是空真。所以**单凭 `Conn` 不能得到请求标志允许继续读取**；能无条件得到的只有请求已读完、对端没有关闭，以及 `keeps c s = true`。`goes_on_wit` 只说明有的状态存在这样的历史。需要为每次实际复用提供历史证据，由 IV-VII-C 处理。

> **IV-VII-C 更新：** `HapServer.ConnM` 为每次复用带上流运行中的模式变化，`HapServer.mode_histories` 由此构造 `History`，IV-O310-1 在 `ConnM` 上关闭；`Conn` 推出 `ConnM` 没有证明。下文的标志位缺口也已补上（`HeadSpec.HeadFlags`、`HeadMain.mach_flags`）。见 [`iv-vii-c.md`](iv-vii-c.md)。

- HTTP/1.0 的响应即使随后关闭，也不写 `close`（`old_unsaid`）。

这组证据直接来自 HAProxy 的源码，不引用 SD-II 的任何定义，R1d 候选可以把它当作独立依据。它有两处缺口：函数模型是阅读得到的（IV-O300-2）；`HeadReads` 不陈述标志位，所以 `CONN_CLO`、`CONN_KAL`、`VER_11` 还没有接到 `Connection` 字段和版本的 HTTP 含义。参考读法一侧的含义已由 `HapConn.hap_req_close` 证明，缺的只是标签机标志位与参考标志相同这一步。因此这里没有宣称 HAProxy 遵守 RFC 9112 §9.6 对 `close` 的要求。

<a id="iv307"></a>
## IV307：代理角色的适用范围

| HAProxy 的活动 | 是否覆盖 |
| --- | --- |
| 前端：从客户端读取请求、决定是否继续读取 | 覆盖，在上述条件下 |
| 流处理：规则改写、缓存、错误响应 | 没有 |
| 后端：选择或复用服务器连接、写出请求 | 没有 |
| 后端：读取响应；前端：写出响应 | 没有；只用到“响应已完成”这一状态 |

后端连接在 `h1s_finish_detach` 中的规则不同：有剩余字节时直接关闭。`HapNext` 只写了前端的情形，不能用于后端。

<a id="iv308"></a>
## IV308：为 HAProxy 到 nginx 的组合保留的接口

组合的左端已经具备：`hap_conn` 按次序给出 HAProxy 保存的请求，`HapHF.hap_request` 把它们写成 HF 的 `request`。右端也已具备：nginx 的双请求定理接受任意以 `ser q1' :: ser q2'` 开头的输入。

| 中间环节 | 现状 |
| --- | --- |
| HAProxy 保存的 `a_i` 到它决定转发的 `q_i'` | 缺少：流处理与规则没有语义 |
| `q_i'` 到后端连接上的实际字节 | 缺少：`h1_make_reqline`、`h1_make_headers`、`h1_make_data` 等写出函数没有合同 |
| 各前端连接的请求怎样排到同一条后端连接 | 缺少：连接池与多路复用没有语义 |
| 写出的字节按次序到达 nginx | 环境前提 |

所以 `Conn` 与 `Holds` 不提转发，也不提 nginx。两个读方各自满足边界安全，不能推出组合安全；缺少的正是上表中写出一侧的内容。

<a id="iv309"></a>
## IV309：见证与检查

`posts_conn` 满足 `hap_conn` 的全部前提。`HapMode.goes_on_wit` 说明“继续读取”的前提可以同时成立。`check-iv-life.sh` 检查 281 条定理没有公理；`check-assumptions-h1.sh` 新增 10 条，只依赖 CompCert 的参数与标准经典公理。没有新增 C 证明，HAProxy 与 nginx 的实现语义 1.0、HF 与 HS 的定义都没有修改。

<a id="iv310"></a>
## IV310：剩余的可信前提与下一步

| 前提 | 类别 |
| --- | --- |
| `CcRead`（H8k1）、`PostRead`（H8f） | 没有证明的函数合同 |
| IV-O300-1、IV-O300-2 | 读源码得到的函数模型 |
| 每次实际复用都有对应的 `History`（IV-O310-1） | 没有证明，只用于 IV306 的请求标志与响应部分 |
| `h1_process_demux` 的循环就是 `DStep`，恢复调用就是 `mcall`；`At` 与真实内存相符（H8k4、H8k5） | 读源码 |
| 标签机的定理代入上层定理 | 跨构建对接 |
| 没有就地改写；没有 Transfer-Encoding；不是 CONNECT | 执行域的限制 |
| 缓冲区不超过 `2^31 - 1` 字节 | 配置 |
| 客户端的字节按次序到达 | 环境 |

**扩展 C 证明的成本与收益：**

| 选项 | 规模 | 收益 | 建议 |
| --- | --- | --- | --- |
| `h1m_init_req` | 一个小函数，8 次赋值 | 去掉 IV-O300-1 中初值的一部分 | 可选，收益有限 |
| `h1s_destroy`、`h1s_new` | 需要引入 `h1c`、`h1s`、连接与内存池的结构体，以及多个外部函数合同 | 去掉 IV-O300-1 的大部分 | 暂不投入 |
| 字段值函数（H8k1 的其余四个） | 四个函数，`Connection` 与 `Upgrade` 会就地改写 | 去掉 `CcRead` 的大部分 | 只在需要完整 C 结论时投入 |

建议下一轮直接进入 **IV-VII-C**：把 `hap_conn` 对应到 HF 的连接运行。需要先证明标签机的 `CONN_CLO` 等标志位与参考标志相同，再引用已有的 `HapConn.hap_req_close` 得到 HF 的持久连接条件，这同时补上 IV306 的缺口。以上扩展都不阻塞这一步。

本轮没有涉及通用内存安全、终止性与并发安全。

**合入后的完整构建（IV-F93）。** PR 682 的合并提交是 `12100f5`。它自己没有对应的构建记录：合入流程随后推送了 `97c9617`，main 的构建跑在后者上。依据如下：

| 核对 | 结果 |
| --- | --- |
| `97c9617` 与 `12100f5` 的关系 | 前者的唯一父提交是后者；两者只差 `docs/` 下 6 个生成的入口文档 |
| 输入指纹（`scripts/vst/vstplan.py`） | 两个提交相同：`haproxy/h1` 为 `8ef71d9d6db1…`，`haproxy/main` 为 `e61ae435b792…` |
| 指纹是否覆盖新增文件 | `haproxy/h1` 的输入含 `h1/bridge/` 的全部 10 个文件，以及 `bridge/HeadSpec.v`、`bridge/HapNext.v` |
| main 构建 | [运行 51774042638](https://github.com/tut1vog/fv-http/actions/runs/51774042638)：两个目标都没有可复用的旧结果，都从头构建并通过；日志中的 `haproxy/h1` 指纹与上面相同 |
| 假设检查 | `check-assumptions-h1`：107 条，只有 CompCert 的参数与标准经典公理 |

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 同一连接上任意多个请求的内容、消费与来源 | `HapMany.hap_conn` | `IncOk`、`QuietOk`、`InitOk`、`HeadReads`；执行域的限制 |
| 恰好两个请求 | `ConnHS.hap_two_next` | 同上 |
| 标签机的头部读法 | `HeadMain.mach_reads`、`HeadInc.mach_inc_reads` | `mcfg_ok`、`CcRead`、`PostRead` |
| 标签机满足四个阶段前提 | `HeadInc.mach_premises` | 同上 |
| CONNECT 上的差异 | `HeadCon.connect_differs` | 函数模型 |
| `HReuse` 由代码路径推出 | `HapReuse.reuse_derived` | `InitOk`、`At`、`Next` |
| 复用后的状态恰好是初始状态加剩余字节 | `HapNext.next_start` | 同上 |
| 完成的请求已完整收到 | `LifeHS.hap_whole`、`HapHF.hap_ahead` | `HeadReads` 等 |
| 继续读取的必要条件 | `HapMode.goes_on`、`HapMany.conn_allowed` | `At`、`Next`；请求标志与响应部分另需 `History` 存在（IV-O310-1） |
| 模型中不存在 `Next` 的充分条件 | `HapMode.stops` | `At`、`History` |
| 模式变为关闭而响应没有说明 | `HapMode.stops_unsaid` | 模式函数层的见证 |
| 前提可以同时成立 | `ConnWit.HapC.posts_conn`、`HeadTwo.two_on_machine` | 函数模型 |
