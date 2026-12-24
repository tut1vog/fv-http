# SD-II-D：HTTP/1.1 请求响应联合安全性质（SD231–SD240）

SD-II-C 把 R3、R7 接到了 HTTP 消息，但响应方向只有视图前缀，响应归属由构造给定（SDII-F13、F14）。本轮建立一条 HTTP/1.1 连接上请求与响应的联合执行，从事件推出实际归属，写出字节级的响应 R1，并构造、证明第一版联合安全性质 `H1Integrity`。都是候选，不是冻结定义；SD 1.0 及其他冻结数据没有修改。

- 定义与证明：`theories/H1Joint.v`。
- 登记：`evidence/sd-ii-d/joint.json`（条款、定理与未满足的条件）；检查：`make check-sd-ii-d`。

**基线。** 本分支从 PR #625（SD-II-C，含 SDII-F11–F16 的整改，提交 `868ff1e`）分出，#620、#623、#625 都尚未合入。判断由实施 agent 一人作出，没有第二人复核。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

评审要求回答：

$$\forall E\in\mathrm{H1Exec}(P),\quad \mathrm{H1Integrity}(P,E)\ ?$$

回答是**有条件的肯定，并给出严格的否定**（`H1Joint.h1_integrity`、`H1Joint.h1_integrity_fails`）：

1. 在合规执行域 `H1Exec`（第 8 节）的每一次运行上，传输层的条款都成立：策略可接纳、请求方向字节级 R1、响应方向字节级 R1、R7（`H1Joint.h1_transport`）。R7 中的实际归属由事件推出：响应来自哪个写出、为哪次读取而产生、那次读取来自哪个请求；客户端的归属由它的待响应队列算出。
2. 其余两项是前端检查的纪律，不是传输能保证的：检查在前端自己的视图上作出（`R3int`），并覆盖它转发的每个请求（R6，`Gated`）。在同一次运行上，`H1Integrity` 成立**当且仅当**这两项成立（`h1_integrity`）。
3. 所以全称命题一般不成立：后端读到的请求中只要有一个前端没有检查，`H1Integrity` 就不成立（`h1_integrity_fails`）。这里没有把待证性质放进执行域：`H1Exec` 只约束各组件的协议行为，R1、R7 都是推出的，R3int 与 R6 是由等价式给出的剩余条件。
4. 四个反例说明 R7 的每个组成部分都不可省，各自对应历史现象（第 6 节）。

## 1. 联合事件类型（SD231）

一条 HTTP/1.1 连接，前端（连接的客户端）写请求、读响应，后端读请求、写响应。联合执行 `jexec` 记录事件在两条字节流中的位置：

| 字段 | 事件 | 来源 |
| --- | --- | --- |
| `x_cw` | 前端写出的请求，在请求流中的区间 | 前端 |
| `x_sr` | 后端读出的请求的区间 | 后端的读取器 |
| `x_prod`、`x_fin` | 后端写出的每个响应为哪次读取而产生，是否为最终响应 | 后端 |
| `x_sw` | 后端写出的响应在响应流中的区间 | 后端 |
| `x_cr` | 前端读出的响应的区间 | 前端的读取器 |
| `x_cfin` | 前端把哪些响应当作最终响应 | 前端 |

**复用的已有模型。** 请求方向：`TwoHop.ffaithful_on`、`TwoHop.fbe_spec`（RFC 解析配置）、`ReqFwd.qw_bytes`、`ReqFwdDev.qw_ok_ctl`；响应方向：`RPair.rfaithful`、`RPair.rs_ok`、`RPair.upto_close`；R3 与策略：`HIHttp.hx`、`HIHttp.hpol`、`HIAdmit.Admissible`、`HISem`。HS 的 `ProtoExec` 与 HF 的请求语义没有接入（第 10 节）。

## 2. 来源关系（SD232、SD233）

| 定义 | 含义 |
| --- | --- |
| `req_src x j` | 后端第 $j$ 次读取来自哪个写出：区间相同的那个前端写出 |
| `resp_src x r` | 前端第 $r$ 次读取的响应来自后端的哪个写出 |
| `actual x r` | 前端第 $r$ 次读到的响应实际回答的请求：它的写出 → 产生它的那次读取 → 那次读取的来源 |

`actual` 完全由事件计算：没有对应写出、没有产生记录或读取没有来源时为 `None`。这就是评审要求的“请求提交 → 响应产生 → 响应发送 → 客户端归属”的链条。

## 3. 字节级 R1（SD234）

$$R1(w,r)\iff \mathrm{NoDup}(w)\land\mathrm{Excl}(w)\land\exists k\le|w|,\ r=\mathrm{firstn}\ k\ w$$

写出的区间两两不同、互不重叠（`Excl`：前一个的终点不超过后一个的起点），读出的区间恰好是前 $k$ 个写出的区间：起点、足迹、写方（下标）与排他性都由区间给出。`R1req`、`R1resp` 分别取请求与响应方向。

| 定理 | 内容 |
| --- | --- |
| `req_spans` | 在写方类上忠实的读取器（`ffaithful_on P R be`）读一串 `P` 写出：读出的区间是前 $k$ 个写出的区间，视图与写出对应 |
| `resp_spans` | 忠实的响应读取器读 `rs_ok` 的响应：读出的区间是前 $k$ 个写出的区间，视图是写出的视图 |
| `fbe_spans_stream` | 区间读取与 `TwoHop.fbe_stream` 读出同样的视图，所以 R3 的执行 `HIHttp.hx` 与本模型是同一次读取 |

这是 SDII-F13 要求的、以字节边界与来源陈述的响应 R1，取代 SD-II-C 的视图前缀。

## 4. 客户端的待响应队列与归属（SD235）

`client x r`：RFC 9112 §9.2，前端把第 $r$ 个读到的响应交给第一个尚未得到最终响应的请求；它当作最终响应的响应使队列前进一位（`cl_from`）。所以客户端的归属只取决于它认为哪些响应是最终的。

## 5. 中间响应、关闭与协议切换（SD236）

| 情形 | 处理 | 定理 |
| --- | --- | --- |
| 中间响应（1xx） | 事件层：`x_fin`、`x_cfin` 区分中间与最终响应，`Serves` 容许每个请求之前有任意多个中间响应 | `j_interim_as_final`（PH-40） |
| 合法关闭 | 读取器在结束连接的响应之后停止，R1 只要求读出的是写出的前缀；关闭后未回答的请求留在队列中，不被归属 | `j_close`（PH-51） |
| 协议切换（101、CONNECT） | HTTP 交换在此结束，之后的字节不是响应；把它们读成响应，R1 与 R7 都不成立 | `j_after_switch` |

字节模型中的响应都是 `rw_ok`（状态码 200 到 999，不含 CONNECT），中间响应只在事件层，没有字节级的读写。

## 6. R7 接入联合执行（SD237）

`R7j`：

$$R7_j(x)\iff\forall r<|x_{cr}|,\ \exists i,\ \mathrm{actual}(x,r)=\mathrm{Some}\ i\land\mathrm{client}(x,r)=\mathrm{Some}\ i$$

两边都由事件算出，没有给定的归属序列。

**`r7_of_parts`**：`WF`（各列表长度一致）、`R1req`、`R1resp`、`ServerOrder`（后端按读取次序回答，每个请求先有任意多个中间响应、再有一个最终响应，RFC 9112 §9.3，N7-02）、`ClientFinal`（前端识别最终响应）推出 $R7_j$。这几项都不是 R7，每一项都可以单独不成立而使 R7 不成立：

| 反例 | 不成立的部分 | 其余部分 | 历史现象 |
| --- | --- | --- | --- |
| `j_swapped` | `ServerOrder`：流水线的回答次序颠倒 | R1req、R1resp、ClientFinal 成立 | PH-42 |
| `j_interim_as_final` | `ClientFinal`：前端把 100 当作最终响应 | R1req、R1resp、ServerOrder 成立 | PH-40 |
| `j_extra_read` | `R1req`：后端从一个写出中读出两个请求 | R1resp、ServerOrder、ClientFinal 成立 | PH-09、PH-23 |
| `j_after_switch` | `R1resp`：协议切换后的字节被读成响应 | — | — |

这些都是模型中的抽象执行，不是对任何实现的复现。PH-42 的证据等级仍是抽象层 `CONFIRMED`：`j_swapped` 在联合事件模型上给出了同样的结论，归属由事件推出，但没有对应的字节级实现执行。

## 7. 固定策略的 $R3^+_{\mathrm{live}}$ 与 R6（SD238）

策略 `P1 = HIHttp.hpol hid g d rn`：前端的写出到后端的读取是 `Wire` 一跳，恒等步骤，不授予任何方面，所以可接纳（`wire_admissible`）。检查记录 `chk` 是执行的事实，不由模型构造。

- $R3^+_{\mathrm{live}}$（`HISem.R3plus_live`）：由 `HIHttp.twohop_r3plus` 与 `HISem.strict_live` 得到，前提是 `R3int`。
- R6：`HISem.Gated P1 e q 0`，前端转发的每个请求都有一条检查记录。`ungated_read`：后端读到的某个请求在前端没有检查记录时，R6 不成立。PH-11 的字节级执行（`TwoHop.first_request_validation_bypass`）就是这种情形。

## 8. 第一版联合安全性质（SD239）

$$
\begin{aligned}
\mathrm{H1Integrity}(P,E)\equiv{}& \mathrm{Admissible}(P)\land R1_{\mathrm{req}}(E)\land R1_{\mathrm{resp}}(E)\\
&\land R3^+_{\mathrm{live}}(P,E)\land R6(P,E)\land R7_j(E)
\end{aligned}
$$

全部条款都在同一次运行上：`h1x u` 是联合事件，`hxe u chk` 是同一次读取上的 R3 执行（`same_reading`）。

**合规执行域 `H1Exec`**（`h1run` 的参数）：

| 组件 | 要求 | 依据 |
| --- | --- | --- |
| 前端写出 | 每个请求 `qw_ok_ctl` | 已有的写方定理（nginx、HAProxy 等，见 `TwoHop.v`） |
| 后端读取 | RFC 解析配置 `fbe_spec q` | `TwoHop.ffaithful_spec` |
| 后端应答 | `serve` 的每个回答 `rw_ok`，回答所读的方法，按关闭分帧时关闭连接；按读取次序逐个回答 | `answers_f`、`RPair.upto_close` |
| 前端读取 | 忠实的响应读取器，按待响应请求的方法读取 | `RPair.rfaithful`；每个 RFC 响应配置都是（`h1exec_rfc`） |

`H1Exec` 不含 R1、R7、R3int 或 R6 中的任何一项。

## 9. 证明与未满足的条件（SD240）

| 定理 | 内容 |
| --- | --- |
| `h1_transport` | `H1Exec` 的每次运行：`WF`、`R1req`、`R1resp`、`ServerOrder`、`ClientFinal`、$R7_j$。`ServerOrder` 与 `ClientFinal` 是由模型算出的，前端由读到的状态码判断是否最终 |
| `h1_integrity` | `H1Exec` 的每次运行：$\mathrm{H1Integrity}\iff R3int\land\forall q,\ \mathrm{Gated}$ |
| `h1_integrity_fails` | 后端读到的请求中有一个没有前端的检查记录时，`H1Integrity` 不成立 |

**未满足或未表达的条件**（登记在 `joint.json`）：

- **U1 前端的检查纪律**：`R3int` 与 R6 不由传输保证，是等价式中的剩余条件。
- **U2 中间响应**：只在事件层；字节模型中的响应都是最终响应。
- **U3 协议切换与隧道**：在模型之外，只有事件层的反例。
- **U4 后端的应答次序**：`H1Exec` 中的后端按读取次序应答；乱序的应用不在域内，`j_swapped` 给出这时 R7 不成立。
- **U5 目标语义**：`hnf` 的目标部分仍是临时实现（D-HF-01）；`R3canon`、`CanonInterp` 是 SD-II-C 提出的未批准候选，没有放进 `H1Integrity`。
- **U6 范围**：一条连接、两方、HTTP/1.1；R6 只在前端；没有中间代理、多路复用与 HTTP/2。
- **U7 生命周期**：关闭由前缀与队列表达（`j_close`），超时与时间没有表达；本域中没有发现需要独立 R5 的情形。
- **U8 复用**：HS 的 `ProtoExec` 与 HF 的请求语义没有接入；`qw_ok_ctl` 与 `SpecSends` 的关系没有在本轮使用。

## 10. 局限与下一步

- 判断由一人作出；反例都是小的抽象执行；没有证明任何实现满足 `H1Integrity`，只证明了在所列组件要求下的条件性结论。
- `H1Exec` 的后端应用 `serve` 是任意函数，只要求回答所读的方法与 `rw_ok`；后端在读取与应答之间的其他行为不在模型内。
- 下一步：把中间响应接入字节模型；把 HS 的 `ProtoExec` 与 `H1Exec` 对应起来；把 `hnf` 的目标部分换成 HF 的定义；评审是否把 `R3canon` 纳入 `H1Integrity`；用联合事件模型重新评价 R7 类的历史单元（PH-39、PH-40、PH-43）。HTTP/2 降级扩展按评审裁决暂缓。
