# SD-II-D：HTTP/1.1 请求响应联合安全性质（SD231–SD240）

SD-II-C 把 R3、R7 接到了 HTTP 消息，但响应方向只有视图前缀，响应归属由构造给定（SDII-F13、F14）。本轮建立一条 HTTP/1.1 连接上请求与响应的联合执行，从事件推出实际归属，写出字节级的响应 R1，并构造、证明第一版联合安全性质 `H1Integrity`。都是候选，不是冻结定义；SD 1.0 及其他冻结数据没有修改。

- 定义与证明：`theories/H1Joint.v`；R1Exact 与 SD 1.0 的比较：`theories/H1Exact.v`（SDII-F17）。
- 登记：`evidence/sd-ii-d/joint.json`（条款、定理与未满足的条件）；检查：`make check-sd-ii-d`。

**基线。** 本分支从 PR #625（SD-II-C，含 SDII-F11–F16 的整改，提交 `868ff1e`）分出，#620、#623、#625 都尚未合入；SDII-F17 用到 SC-III 的结果，因此合并了 main（含 #616）。判断由实施 agent 一人作出，没有第二人复核。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

评审要求回答：

$$\forall E\in\mathrm{H1Exec}(P),\quad \mathrm{H1Integrity}(P,E)\ ?$$

回答是**有条件的肯定，并给出给定检查缺失时的条件性否定**（`H1Joint.h1_integrity`、`H1Joint.h1_integrity_fails`），以及域中的一个具体失败成员（`H1Joint.h1_exists_fail`，SDII-F19）：

1. 在合规执行域 `H1Exec`（第 8 节）的每一次运行上，传输层的条款都成立：策略可接纳、请求方向字节级 R1、响应方向字节级 R1、R7（`H1Joint.h1_transport`）。R7 中的实际归属由事件推出：响应来自哪个写出、为哪次读取而产生、那次读取来自哪个请求；客户端的归属由它的待响应队列算出。
2. 其余两项是前端检查的纪律，不是传输能保证的：检查在前端自己的视图上作出（`R3int`），并覆盖**后端读到的**每个前端请求（R6，`Gated`；SDII-F24：前端写出而后端没有读到的请求不产生义务）。在同一次运行上，`H1Integrity` 成立**当且仅当**这两项成立（`h1_integrity`）。
3. 所以全称命题一般不成立：后端读到的请求中只要有一个前端没有检查记录，`H1Integrity` 就不成立（`h1_integrity_fails`，条件性否定：检查缺失是前提）。`h1_exists_fail` 给出存在性：一个具体的合规运行 `u0`（一个 GET，RFC 后端，204 回答，RFC 客户端），前端的检查由它自己对写出视图的判定产生（`chk_of`），什么都不检查，于是 `H1Integrity` 不成立。这只说明域中有这样的成员，不说明这种缺失具有独立的安全意义（SD-II-E）。这里没有把待证性质放进执行域：`H1Exec` 只约束各组件的协议行为，R1、R7 都是推出的，R3int 与 R6 是由等价式给出的剩余条件。
4. 四个反例说明 R7 的每个组成部分都不可省，各自对应历史现象（第 6 节）。
5. 联合性质分成协议保证与策略保证（SDII-F22，第 8 节）：`TransportIntegrity` 在每次运行上成立（`transport_integrity`），剩下的 `PolicyIntegrity` 是前端是否执行它自己的检查策略。后者不成立不是 HTTP 的语义失步。

**整改时发现并修正的一处定义错误。** 初版的 `answers_f` 要求后端对**任意**视图都给出 `rw_ok` 的回答且方法与视图相同；方法为 CONNECT 的视图不可能有这样的回答（`rw_ok` 排除 CONNECT），所以初版的 `H1Exec` 是空的，`h1_transport`、`h1_integrity` 在初版中是空真的。现在 `answers_f` 只约束非 CONNECT 的视图（CONNECT 在模型之外，U3），`h1_transport` 用 `sreads_not_connect`（`qw_ok_ctl` 的写出都不是 CONNECT，后端读到的视图与写出方法相同）补上这一步；`u0_exec` 证明域非空。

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

$$R1_{\mathrm{Exact}}(w,r)\iff \mathrm{NoDup}(w)\land\mathrm{Excl}(w)\land\exists k\le|w|,\ r=\mathrm{firstn}\ k\ w$$

写出的区间两两不同、互不重叠（`Excl`：前一个的终点不超过后一个的起点），读出的区间恰好是前 $k$ 个写出的区间：起点、足迹、写方（下标）与排他性都由区间给出。`R1req`、`R1resp` 分别取请求与响应方向。Rocq 中的名字是 `R1Exact`（SDII-F17）。

| 定理 | 内容 |
| --- | --- |
| `req_spans` | 在写方类上忠实的读取器（`ffaithful_on P R be`）读一串 `P` 写出：读出的区间是前 $k$ 个写出的区间，视图与写出对应 |
| `resp_spans` | 忠实的响应读取器读 `rs_ok` 的响应：读出的区间是前 $k$ 个写出的区间，视图是写出的视图 |
| `fbe_spans_stream` | 区间读取与 `TwoHop.fbe_stream` 读出同样的视图，所以 R3 的执行 `HIHttp.hx` 与本模型是同一次读取 |

这是 SDII-F13 要求的、以字节边界与来源陈述的响应 R1，取代 SD-II-C 的视图前缀。

**R1Exact 与 SD 1.0（SDII-F17，`H1Exact.v`）。** 两者不相同。把一个区间看成锚点为起点、足迹为其字节的写方或读方消息（`hop_of`），SD 1.0 取 SC 的正形式 `HopSI ∧ Exclusive`（`SD10s`）：

| 定理 | 内容 |
| --- | --- |
| `r1exact_sd10` | 写出区间非空时，`R1Exact` 蕴含 SD 1.0 |
| `h1_sd10` | `H1Exec` 的每次运行，请求与响应两个方向都满足 SD 1.0 |
| `sd10_early` | 逆向不成立：一次读取在写出的中途结束，SD 1.0 成立，`R1Exact` 不成立 |
| `sd10_reorder` | 逆向不成立：两次读取各是一个完整写出，但次序颠倒 |
| `exact_iff` | 写出由终点给出且递增、相继读取的终点不减时：`R1Exact` ⟺ SD 1.0 ∧ `Full`（最后一次读取到达它的写出的终点）；复用 `SCChar.aligned_iff` |
| `pi_r1exact` | 每个 PAIR 执行（`HSDomain.pi`）上同样成立；复用 `SCChar.sd10_aligned` |

所以在相继读取的执行上，`R1Exact` 恰好是 SD 1.0 再加上对最后一次读取的一条要求。`H1Exec` 能保证精确前缀（`h1_transport`），这是该执行域的性质；安全定义是否必须要求精确前缀（读取方在最后一个消息中途停止：关闭、拒绝）留给 SD-II-E（SD247）。两个候选都保留。

## 4. 客户端的待响应队列与归属（SD235）

`client x r`：RFC 9112 §9.2，前端把第 $r$ 个读到的响应交给第一个尚未得到最终响应的请求；它当作最终响应的响应使队列前进一位（`cl_from`）。所以客户端的归属只取决于它认为哪些响应是最终的。

## 5. 中间响应、关闭与协议切换（SD236）

| 情形 | 处理 | 定理 |
| --- | --- | --- |
| 中间响应（1xx） | 事件层：`x_fin`、`x_cfin` 区分中间与最终响应，`Serves` 容许每个请求之前有任意多个中间响应 | `j_interim_as_final`（PH-40） |
| 合法关闭 | 读取器在结束连接的响应之后停止，R1 只要求读出的是写出的前缀；关闭后未回答的请求留在队列中，不被归属 | `j_close`（PH-51） |
| 协议切换（101、CONNECT） | HTTP 交换在此结束，之后的字节不是响应；把它们读成响应，R1 与 R7 都不成立 | `j_after_switch` |

字节模型中的响应都是 `rw_ok`（状态码 200 到 999，不含 CONNECT），中间响应只在事件层，没有字节级的读写。

**完成范围（SDII-F21）。** SD236、SD237 完成的是**序列模型**：`jexec` 保存七个事件序列以及它们之间的对应，没有跨序列的统一时序。例如 `client` 用全部请求的个数 `length (x_cw x)` 作为队列长度，因此不能判断某个响应到达时对应的请求是否已经发出。`j_after_switch` 只用一个多出的读取区间表达协议切换之后的情形，模型中没有协议切换事件；它是抽象形态的见证，不是协议切换的形式化。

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

这些都是模型中的抽象执行，不是对任何实现的复现。

**归属证明的范围（SDII-F20）。** 有三个层次：一般的联合记录 `jexec`，其上 `r7_of_parts` 对任意满足五个部分的记录成立；按读取次序应答的字节级运行 `h1run`，其中 `x_prod` 取 `seq 0 (length (swrites u))`，而 `swrites` 是 `serve` 对 `sreads` 逐项作用的结果（`upto_close`），所以写出 $r$ 为读取 $r$ 而产生有构造依据；尚未建立的独立响应产生、完成与调度事件模型。`h1_transport` 是**按序服务器模型下的归属证明**，不是任意服务器调度下的归属证明。PH-42 的证据等级仍是抽象层 `CONFIRMED`：`j_swapped` 在联合事件模型上给出了同样的结论，归属由事件推出，但没有对应的字节级实现执行。

## 7. 固定策略的 $R3^+_{\mathrm{live}}$ 与 R6（SD238）

策略 `P1 = HIHttp.hpol hid g d rn`：前端的写出到后端的读取是 `Wire` 一跳，恒等步骤，不授予任何方面，所以可接纳（`wire_admissible`）。检查记录 `chk` 是执行的事实，不由模型构造。

- $R3^+_{\mathrm{live}}$（`HISem.R3plus_live`）：由 `HIHttp.twohop_r3plus` 与 `HISem.strict_live` 得到，前提是 `R3int`。
- R6：`HISem.Gated P1 e q 0`，**后端读到的**每个前端请求都有一条检查记录。`Gated` 只对在后续组件有后代（`anc`）的请求产生义务；在 `hx` 中就是后端读到的请求（`anc_front`）。由于读取可以只读写出序列的前缀，这与“前端写出的每个请求都经过检查”不同；后者是否需要保护留给独立安全标准的研究（SDII-F24）。`ungated_read`：后端读到的某个请求在前端没有检查记录时，R6 不成立。PH-11 的字节级执行（`TwoHop.first_request_validation_bypass`）就是这种情形。

**R6 的量化范围（SDII-F18）。** `H1Integrity` 中的 R6 是 `forall q, Gated P1 e q 0`：每个请求都必须通过 `Q` 中的**每一种**检查。本轮的定理只适用于 `Q` 中的检查全部是全局强制检查的策略。选择性义务用 `GatedSel A` 表达：只要求适用的检查（`A q i`：检查 $q$ 适用于前端的第 $i$ 个请求），所有检查都适用时与原 R6 相同（`gated_sel_all`）。正常对照 `sel_control`：两种检查，`false` 适用于每个请求，`true` 不适用于任何请求；前端恰好执行适用的检查，`GatedSel` 成立而 `H1Integrity` 不成立。当前 R6 是否过强、实际要保证的是否只是存在有效的授权依据，留给 SD-II-E。

## 8. 第一版联合安全性质（SD239）

$$
\begin{aligned}
\mathrm{H1Integrity}(P,E)\equiv{}& \mathrm{Admissible}(P)\land R1_{\mathrm{req}}(E)\land R1_{\mathrm{resp}}(E)\\
&\land R3^+_{\mathrm{live}}(P,E)\land R6(P,E)\land R7_j(E)
\end{aligned}
$$

全部条款都在同一次运行上：`h1x u` 是联合事件，`hxe u chk` 是同一次读取上的 R3 执行（`same_reading`）。

**协议保证与策略保证（SDII-F22）。**

$$\mathrm{TransportIntegrity}(E)=R1_{\mathrm{req}}\land R1_{\mathrm{resp}}\land R7_j,\qquad \mathrm{PolicyIntegrity}(P,E)=\mathrm{Admissible}(P)\land R^+_{3,\mathrm{live}}\land R6$$

`h1_split`：`H1Integrity` ⟺ 两者的合取；`transport_integrity`：`H1Exec` 的每次运行上 `TransportIntegrity` 成立。“协议不能保证应用遵守它自己的访问控制策略”是 `PolicyIntegrity` 的问题，不应读作“HTTP 协议存在语义失步”。

**合规执行域 `H1Exec`**（`h1run` 的参数）：

| 组件 | 要求 | 依据 |
| --- | --- | --- |
| 前端写出 | 每个请求 `qw_ok_ctl` | 已有的写方定理（nginx、HAProxy 等，见 `TwoHop.v`） |
| 后端读取 | RFC 解析配置 `fbe_spec q` | `TwoHop.ffaithful_spec` |
| 后端应答 | `serve` 对每个非 CONNECT 视图的回答 `rw_ok`，回答所读的方法，按关闭分帧时关闭连接；按读取次序逐个回答 | `answers_f`、`RPair.upto_close` |
| 前端读取 | 忠实的响应读取器，按待响应请求的方法读取 | `RPair.rfaithful`；每个 RFC 响应配置都是（`h1exec_rfc`） |

`H1Exec` 不含 R1、R7、R3int 或 R6 中的任何一项。

## 9. 证明与未满足的条件（SD240）

| 定理 | 内容 |
| --- | --- |
| `h1_transport` | `H1Exec` 的每次运行：`WF`、`R1req`、`R1resp`、`ServerOrder`、`ClientFinal`、$R7_j$。`ServerOrder` 与 `ClientFinal` 是由模型算出的，前端由读到的状态码判断是否最终 |
| `h1_integrity` | `H1Exec` 的每次运行：$\mathrm{H1Integrity}\iff R3int\land\forall q,\ \mathrm{Gated}$ |
| `h1_integrity_fails` | 条件性否定：后端读到的请求中有一个没有前端的检查记录时，`H1Integrity` 不成立 |
| `h1_exists_fail` | 存在性：一个具体的 `H1Exec` 成员，检查由前端自己的判定产生（`chk_of`），`H1Integrity` 不成立 |
| `u0_exec` | 域非空：`u0` 属于 `H1Exec` |

**未满足或未表达的条件**（登记在 `joint.json`）：

- **U1 前端的检查纪律**：`R3int` 与 R6 不由传输保证，是等价式中的剩余条件。
- **U2 中间响应**：只在事件层；字节模型中的响应都是最终响应。
- **U3 协议切换与隧道**：在模型之外（`answers_f` 不约束 CONNECT），只有事件层的抽象形态见证；`jexec` 没有跨序列的统一时序（SDII-F21）。
- **U4 后端的应答次序**：`H1Exec` 中的后端按读取次序应答，归属证明是按序服务器模型下的（SDII-F20）；乱序的应用不在域内，`j_swapped` 给出这时 R7 不成立。
- **U5 目标语义**：`hnf` 的目标部分仍是临时实现（D-HF-01）；`R3canon`、`CanonInterp` 是 SD-II-C 提出的未批准候选，没有放进 `H1Integrity`。
- **U6 范围**：一条连接、两方、HTTP/1.1；R6 只在前端；没有中间代理、多路复用与 HTTP/2。
- **U7 生命周期**：关闭由前缀与队列表达（`j_close`），超时与时间没有表达；本域中没有发现需要独立 R5 的情形。
- **U9 R6 的量化**：R6 对 `Q` 的每一种检查无条件量化，只适用于全局强制检查的策略（SDII-F18）；只对后端读到的前端请求产生义务（SDII-F24，`anc_front`）；`GatedSel` 未进入 `H1Integrity`。
- **U8 复用**：HS 的 `ProtoExec` 与 HF 的请求语义没有接入；`qw_ok_ctl` 与 `SpecSends` 的关系没有在本轮使用。

## 10. 局限与下一步

- 判断由一人作出；反例都是小的抽象执行；没有证明任何实现满足 `H1Integrity`，只证明了在所列组件要求下的条件性结论。
- `H1Exec` 的后端应用 `serve` 是任意函数，只要求回答所读的方法与 `rw_ok`；后端在读取与应答之间的其他行为不在模型内。
- 下一步：把中间响应接入字节模型；把 HS 的 `ProtoExec` 与 `H1Exec` 对应起来；把 `hnf` 的目标部分换成 HF 的定义；评审是否把 `R3canon` 纳入 `H1Integrity`；用联合事件模型重新评价 R7 类的历史单元（PH-39、PH-40、PH-43）。HTTP/2 降级扩展按评审裁决暂缓。

## 11. SDII-F17–F24 整改记录

| 整改项 | 处理 | 依据 |
| --- | --- | --- |
| F17 R1 与 SD 1.0 | 改名 `R1Exact`；`r1exact_sd10`、`h1_sd10` 证明它蕴含 SD 1.0；`sd10_early`、`sd10_reorder` 说明逆向不成立；`exact_iff`、`pi_r1exact` 复用 SC 的 `aligned_iff`、`sd10_aligned`，给出逆向成立需要的条件（相继读取、最后一次读取完整） | 第 3 节 |
| F18 R6 的量化 | 已有定理限定为全局强制检查的策略；`GatedSel`、`gated_sel_all`、正常对照 `sel_control` | 第 7 节 |
| F19 否定的表述 | “严格的否定”收紧为条件性否定；补存在性见证 `h1_exists_fail`（检查由前端自己的判定产生），并修正初版 `answers_f` 使 `H1Exec` 为空的错误 | 第 0、9 节 |
| F20 按序构造 | 区分一般记录 `jexec`、按序应答的 `h1run` 与尚未建立的调度模型 | 第 6 节 |
| F21 事件时序 | SD236、SD237 限定为序列模型；跨序列时序与协议切换事件未表达 | 第 5 节 |
| F23 检查记录的索引 | `chk_of` 加上 `i < length (h_ws u)`；`chk_of_valid`：检查记录对应一个有效的写出；重证 `h1_exists_fail`、`sel_control`（后者用 `anc_front`、`back_le`） | 第 7 节 |
| F24 R6 的量化范围 | 文档与入口摘要改为“后端读到的每个前端请求” | 第 0、7 节 |
| F22 拆分 | `TransportIntegrity`、`PolicyIntegrity`、`h1_split`、`transport_integrity` | 第 8 节 |

评审结论保持：`H1Integrity` 是联合安全性质的候选，不冻结为 SD 2.0，也不作为首页的核心安全结论。`Gated` 保留为全局强制检查策略的特例，`GatedSel` 是后续优先候选。

**有效性检查。** 初版 `H1Exec` 为空（第 0 节）。此后 SD-II 的协议级全称安全定理同时给出一个有实际消息处理的非空见证；本轮是 `u0_exec`、`u0_reads`。三处可能过强或过弱的候选（`R1Exact`、R6、`R3plus_live`）交给 SD-II-E。
