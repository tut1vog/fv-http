# IV-VII-C：HAProxy 的连接复用与 HF 的服务器运行（IV311–IV330）

[IV-VII-A/B](iv-vii-a.md) 说明 HAProxy 在一条连接上读取任意多个请求时，内容与消费位置正确。本轮回答下一个问题：**HAProxy 已经发生的连接复用，能否自行推出 HF 要求的持久连接条件？**

**结论：能。** 每个后面还有请求的请求，都满足 RFC 9112 §9.3 的持久条件。这是结论，不是前提。

```text
HapServer.hap_conform      任意多个请求 q1, …, qn
  ConnM（一条连接的执行，每次复用带有连接模式的证据）
  ∧ 头部阶段的合同 HeadReads、HeadFlags
  ∧ 客户端写出 ser q1, …, ser qn，其后任意
    ⟹ q1, …, q(n-1) 都满足 ReqPersists
     ∧ HAProxy 保存的第 i 个请求与 qi 对应
     ∧ ∃ h, SRun d sfresh h ∧ Follows d qs … h
     ∧ HS 有一条执行，第 i 次提交恰好是第 i 次写出
```

**适用范围。** 与 IV-VII-A/B 相同：前端读取客户端的请求；方法不是 CONNECT；没有 Transfer-Encoding；头部没有被就地改写；给定的执行中最后一个请求也已完成；请求由 `ser` 写出，因此是 HTTP/1.1。对最后一个请求没有持久性要求，它可以关闭连接。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - `ReqPersists` 不再是独立前提（[IV320](#iv320)）。
   - 每次复用的 `History` 不再是给定的（IV-O310-1 在 `ConnM` 上关闭），它由流的运行构造（[IV311](#iv311)）。
   - 标签机的 `CONN_CLO`、`CONN_KAL`、`VER_11` 与参考标志相同，成为定理，条件是字段值函数的合同（[IV314](#iv314)）。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV330](#iv330)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.3 与 §9.6 的服务器一侧：在上述条件下，HAProxy 不会在带有 `close` 选项的请求之后，继续从同一连接上读取并处理下一个请求。

<a id="iv311"></a>
## IV311–IV313：每次复用的模式历史

上一轮的缺口是：`conn_allowed` 对“每个满足 `History` 的历史”成立，却没有要求这样的历史存在。

`HapStream.Stream x tr y l` 把一个请求的调用者步骤 `tr` 与写连接模式的位置 `l` 放在同一条运行中：

| 事件 | 代码位置（`src/mux_h1.c`，3.5.0） |
| --- | --- |
| 读完头部的那一步，用解析器留下的标志调用 `h1_set_cli_conn_mode` | 2163 |
| 任意两步之间，写出一个响应头部 | 2959，以及 2939、2945、2952 |
| 任意两步之间，`h1_report_glitch` | 538 |

- `stream_history`：读完头部之后，`l` 中**恰好有一次**请求自己的模式变化，使用的就是状态中仍保存的标志。为此证明了请求标志在头部之后不再被写（`step_past`）。
- `stream_any`：调用者的任何运行都能扩展为一条 `Stream`，所以它没有限制运行本身。
- `tracked`：如果流的标志就是这些写入的结果，`History` 成立。

`HapServer.ConnM` 是带有这组证据的 `Conn`。每次复用要求的是 `s_kal s = is_kal (mode m)`，即“标志等于各次写入的结果”。它没有要求标志仍为真；标志为真来自 `h1s_destroy` 决定保留连接（`keeps`）。`mode_histories` 因此对每次复用给出历史、请求标志与各响应的结论。

**`Conn` 与 `ConnM` 的关系（IV-F94）：**

| 方向 | 状态 |
| --- | --- |
| `ConnM` 推出 `Conn` | 已证（`HapServer.connm_conn`） |
| `Conn` 推出 `ConnM` | **没有证明** |

`stream_any` 只说明调用者的运行可以扩展为一条 `Stream`；它没有说明流的最终标志与这条运行的模式历史一致。所以 IV-O310-1 只在 `ConnM` 上关闭。原来的 `Conn` 仍然没有模式更新的证据。真实执行的标志确实等于各次更新的结果，这一责任归入 IV-O300-2。

> **IV-VII-D 更新：** `Conn` 推出 `ConnM` 是假的，反例见 `HapSafeWit.mode_free`（[IV348](iv-vii-d.md#iv348)）。

<a id="iv314"></a>
## IV314–IV316：标志位与参考语义

新的接口 `HeadSpec.HeadFlags` 说明完成的头部调用返回的标志：

| 标志 | 等于 |
| --- | --- |
| `VER_11` | 参考函数对版本的判断 `ver11` |
| `CONN_CLO` | 参考标志 `ix_clo`，或 HTTP/1.0 带有 Transfer-Encoding |
| `CONN_KAL` | 参考标志 `ix_kal` |

- 标签机满足它：`HeadMain.mach_flags`、`HeadInc.mach_inc_flags`。
- 重新开始解析时，代码保留先前的两个标志，因为已改写的值不会再出现。关系 `FX` 因此带有调用开始时的两个标志；新请求的首次调用两个都是假，由此得到上表。
- **代价：** 字段值函数的合同 `CcRead`（H8k1）增加了两个标志位，范围见下表。

**H8k1 的加强范围（IV-F98，在此冻结）。** 下列义务是本轮新增的，都没有对 C 证明：

| C 函数 | 合同字段 | 新增的义务 |
| --- | --- | --- |
| `h1_parse_connection_header` | `rd_conn` | 返回标志的 `CONN_CLO`、`CONN_KAL` 等于传入的标志与参考函数 `conn_parse` 结果的并 |
| `h1_parse_xfer_enc_header` | `rd_te` | 成功时这两位仍与参考状态对应；参考函数不改变它们，所以 C 函数也不能改变 |
| `h1_parse_upgrade_header` | `rd_upg` | 同上 |
| `http_parse_cont_len_header` | `rd_cl` | 没有新的结论；它的返回值中没有标志 |

IV-VII-A/B 使用的旧版合同没有约束这两位，因此**不足以支持 [IV320](#iv320)**：由它推不出 `HeadFlags`。旧版足以支持 `HeadReads` 与 `HapMany.hap_conn`。除此之外合同没有变化。
- `HeadReads` 保持不变。不涉及连接持久性的定理不需要 `HeadFlags`。

<a id="iv317"></a>
## IV317–IV319：继续读取所需的 HF 条件

`HapHFConn.flags_persist` 对 HF 能读取的任意请求（包括 HTTP/1.0）给出等式：

```text
req_keeps 标志 = persistent(版本, 字段) ∧ ¬(HTTP/1.0 ∧ 有 Transfer-Encoding)
```

右边第二项是 §6.1 要求关闭的情形。结合 `HapMode.goes_on`，每个后面还有请求的请求都满足 `ReqPersists`（`kept_persists`）。这里复用了 `theories/HapConn.v` 中的 `hap_keep_rfc`；没有直接引用 `hap_req_close`，因为它以参考函数的完整接受结果为前提，而这里只有标签机的标志。

<a id="iv320"></a>
## IV320：是否仍需要独立的 `ReqPersists`

**不需要。** `HapServer.kept_reqs_persist` 对 `q1, …, q(n-1)` 给出 `ReqPersists px`，`px` 任意。它的依据是：

1. `keeps`：连接被保留，所以标志仍为真；
2. `mode_kal`：标志只会被清除，所以请求自己的那次变化没有清除它；
3. `flags_persist`：没有清除，当且仅当 §9.3 允许保持。

这个结论的执行域是 `ConnM`，不是 `Conn`（[IV311](#iv311)）。替代它的前提都是关于实现的：`HeadFlags`（标签机上是定理）与连接模式的函数模型（IV-O300-2）。它们不提 HF，也不提下一个请求是否合法。

<a id="iv321"></a>
## IV321–IV326：任意请求序列的 HF 运行

`HapServer.hap_server` 对请求数归纳，得到 HF 服务器的一条运行。

| 编号 | 内容 | 位置 |
| --- | --- | --- |
| IV321 | 调用者的每一步，在 HF 中是一次字节到达、对端结束，或没有变化 | `hf_step`、`hf_star` |
| IV322 | HF 取走的恰好是 `q1, …, qn`，按次序 | `fo_log` |
| IV323 | HF 收到的全部字节就是 HAProxy 收到的字节 | `fo_all` |
| IV324 | 每个后面还有请求的请求结束时，HF 运行经过一个状态：已取走前 `i` 个请求，位置在它们的字节之后 | `fo_kept` |
| IV325 | 该状态的剩余输入等于 HAProxy 分离这个流时缓冲区的内容；最后状态也一样 | `fo_kept`、`fo_left` |
| IV326 | HAProxy 保存的内容与 HF 取走的请求对应 | `hap_conform` 中的 `Holds` |

等待期间到达的字节与对端的结束，都在下一个请求之前作为 HF 的步骤出现。最后状态是否还能继续读取，由最后一个请求决定（`fo_mode`）。

HF 一步取走整个请求，HAProxy 分多步读取；所以请求中途的对应是“HF 的输入仍包含该请求到目前为止的全部字节”。

**没有包含响应。** HF 的运行没有回答任何请求，合法但不完整。HAProxy 在继续读取之前已写完响应，这一点在 `keeps` 中；响应的内容没有语义，所以没有声称 HF 的回答步骤。

<a id="iv327"></a>
## IV327：HAProxy 的角色

§9.3 对代理多一条限制：代理不得与 HTTP/1.0 的客户端保持持久连接。

| 请求 | 作为反向代理（网关） | 作为 §9.3 所说的代理 |
| --- | --- | --- |
| HTTP/1.1 | 符合 | 符合（`kept_proxy`） |
| HTTP/1.0，带 `keep-alive` | 请求侧判定一致（`kept_persists`） | 请求侧保持连接判定与 HF 的代理持久条件**存在差异**，实际连接复用尚未证明（`old_client`） |

- 主定理 `hap_conform` 对任意 HF 配置 `d` 成立，包括 `k_proxy d = true`，因为 `ser` 写出的请求都是 HTTP/1.1。
- `HapHFConn.old_client` 是模型中的见证：对一个带 `keep-alive` 的 HTTP/1.0 请求，头部标志允许 HAProxy 继续读取，参考函数接受这个请求，`ReqPersists false` 成立，`ReqPersists true` 不成立。它没有给出一条实际发生复用的双请求执行，所以没有证明 HAProxy 在这种情形下违反 §9.3（IV-F95）。
- 反向代理按 RFC 9110 §3.7 属于网关，对客户端表现为源服务器，对应 `k_proxy d = false`。把 HAProxy 配置为由客户端选定的正向代理时，应使用 `k_proxy d = true`，上表的判定差异随之出现。

所以角色不影响本轮的 HTTP/1.1 结论。HTTP/1.0 的差异单独记录，没有扩大主定理的范围。

<a id="iv328"></a>
## IV328：三个请求的非空见证

`HapServerWit.three_requests` 满足 `hap_conform` 的全部前提。客户端写出两个 POST（正文 `hello`、`goodbye`）与一个带 `Connection: close` 的 GET：

| 到达时刻 | 字节 |
| --- | --- |
| 第一个流 | 第一个请求，以及第二个请求的前 9 个字节（预读） |
| 第一次等待 | 第二个请求的一部分，切分点在正文中 |
| 第二个流 | 正文的其余 4 个字节，以及第三个请求的前 4 个字节 |
| 第二次等待 | 第三个请求的 10 个字节 |
| 第三个流 | 首次头部调用等待更多输入，其余字节随后到达 |

前两个请求满足 `ReqPersists`，第三个不满足，HF 运行最后停在 `Halted`。前两个流的历史各包含一次响应的模式更新（`PRes p_ok`）；最后一个流没有这一要求。这里只有模式更新，没有响应字节的语义（IV-F96）。头部阶段 `CF` 使用参考函数，并返回参考标志；`HeadWit.ref_flags` 是标签机一侧的对应见证。它们都是模型中的计算，没有在真实软件上运行。

**这个见证只用于服务器一侧（IV-F97）。** 第三个请求带有 `Connection: close`，而 HAProxy 的最终缓冲区中还有额外的字节 `more`。对服务器的运行 `SRun` 这完全合法：到达的字节没有限制。但合法的 HF 客户端说了 `close` 之后不能再写，所以没有客户端运行能覆盖这些字节，这个见证不能用于客户端与服务器的联合运行。IV-VII-D 另外构造满足客户端覆盖条件的见证。

<a id="iv329"></a>
## IV329：与 nginx 对照

| 项目 | nginx（IV-VI-E） | HAProxy（本轮） |
| --- | --- | --- |
| 请求数 | 恰好两个 | 任意有限个 |
| `ReqPersists` | 独立前提，不能去掉 | 结论 |
| 多个 `Connection` 行 | 后一行覆盖前一行，`close` 之后的 `keep-alive` 使连接保持（`HFWit.dev_kept_open`） | 各行的标志合并，任一行有 `close` 就关闭（`HapConn.hap_conn_two_lines`） |
| HF 运行存在 | 当且仅当 `ReqPersists`（`ngx_two_taken_iff`） | 总是存在 |
| 正文入口后不再读入 | 需要 `Continuous` | 不需要；等待与读取都可以有字节到达 |
| 角色 | `k_proxy d = false` | 任意 `d` |

差别来自实现对 `Connection` 的处理，不是证明方法：nginx 一侧有模型中的反例，前提不可能去掉。

<a id="iv330"></a>
## IV330：可信前提，与 HS 安全性质的迁移条件

| 前提 | 类别 |
| --- | --- |
| `CcRead`（H8k1，本轮加强）、`PostRead`（H8f） | 没有证明的函数合同 |
| IV-O300-1、IV-O300-2 | 读源码得到的函数模型。IV-O300-2 现在是主定理的前提：上表列出的写入位置完整，并且每处行为如 `HapMode` 所写 |
| H8k4、H8k5，`At` 与真实内存相符 | 读源码 |
| 标签机的定理代入上层定理 | 跨构建对接 |
| 没有就地改写；没有 Transfer-Encoding；不是 CONNECT | 执行域的限制 |
| 缓冲区不超过 `2^31 - 1` 字节；字节按次序到达 | 配置与环境 |

本轮没有新增 C 证明，也没有修改冻结的 1.0 定义。IV-O310-1 在 `ConnM` 上关闭。

**把 HS 的安全性质迁移到 HAProxy**（nginx 一侧为 IV-VI-F）需要：

| 条件 | 现状 |
| --- | --- |
| HF 服务器运行 | 已有（`hap_server`） |
| 覆盖全部到达字节的 HF 客户端运行，并且客户端没有发出 FIN | 前提。最后一个请求带有 `close` 时，客户端不能再写后续字节 |
| 服务器一侧没有见到 FIN | 等价于最后状态的 `d_eos` 为假（`fo_end`） |
| 两者合成一条 `JRun` | 可以直接使用 `NgxTwoSafe.joint`，它不提 nginx |
| 由 HAProxy 的消费位置构造的观察，并证明它等于 `JRun` 的观察 | 缺少。位置已由 `fo_kept` 与 `fo_place` 给出 |

因此下一步只需要构造观察并合成运行，不需要新的实现证据。安全结论仍只涉及客户端与 HAProxy 之间的一跳。

**检查。** `scripts/check-iv-life.sh` 检查 313 条定理，`scripts/check-iv-hf.sh` 检查 81 条，标签机一侧的假设检查有 110 条。

本轮没有涉及响应内容、后端连接池与转发、CONNECT 的全面支持、通用内存安全、终止性与并发安全。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| HF、HS 与内容对应的合并结论 | `HapServer.hap_conform` | `ConnM`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`、`HeadFlags`；执行域的限制 |
| 复用推出 `ReqPersists` | `HapServer.kept_reqs_persist` | 同上 |
| HF 服务器运行与位置对应 | `HapServer.hap_server`、`HapServer.Follows` | 同上 |
| 每次复用的模式历史 | `HapServer.mode_histories` | `ConnM`、`InitOk` |
| 从流的运行得到 `History` | `HapStream.tracked`、`HapStream.stream_history` | 流的标志等于各次写入的结果 |
| 请求标志与 §9.3 的等式 | `HapHFConn.flags_persist` | `HeadReads`、`HeadFlags` |
| 标签机的标志 | `HeadMain.mach_flags`、`HeadInc.mach_inc_flags` | `mcfg_ok`、`CcRead`、`PostRead` |
| 角色的差异 | `HapHFConn.kept_proxy`、`HapHFConn.old_client` | 后者是模型见证 |
| 前提可以同时成立 | `HapServerWit.three_requests` | 函数模型 |
