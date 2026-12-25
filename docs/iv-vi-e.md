# IV-VI-E：nginx 对 HF 连接级请求语义的符合性（IV271–IV280）

IV-VI-D 证明了 nginx 在一条连接上依次读取两个请求时，内容与边界都正确。它还没有使用独立建立的连接语义（HF-III-C）。本轮把给定的 nginx 执行逐状态对应到 HF 服务器的运行 `HFServerConn.SRun`。

**结论：** `NgxTwoHF.ngx_two_taken`。对每个给定的连续双请求执行，如果第一个请求按 RFC 9112 §9.3 允许连接保持，那么 HF 的服务器有一条运行，读入与 nginx 相同的字节，依次取走 `q1`、`q2`，每次取走后剩余的字节与 nginx 剩余的相同：

```text
TwoExec(w, e) ∧ TwoRepr(x, e) ∧ Continuous(e) ∧ 合同
  ∧ ser_ok q1 ∧ ser_ok q2 ∧ Short(w) ∧ ReqPersists false q1
  ⟹ ∃ h, SRun d sfresh h ∧ TwoTaken(e, h)          （d 是任意非代理配置）
```

**这条 HF 运行与 nginx 执行的联系：**

- HF 状态不是另选的。给定当前处理的是第几个请求，以及此前的消费记录，`hf_at` 由 nginx 的状态算出 HF 的状态。
- HF 在 `W_take` 时用一步消费整个请求。因此在取走之前，HF 的输入是当前请求开始以来收到的**全部**字节，**包括 nginx 解析器已经检查过的字节**，它不等于 nginx 尚未解析的部分。两边只在请求的边界上比较剩余字节（IV-F83）。
- nginx 路径上的**每一个**状态都有对应的 HF 状态，HF 运行依次经过它们（`tt_first`、`tt_second`）。
- 第一次取走之后的 HF 状态，恰好等于 nginx 第二个请求入口处的对应状态（`tt_take1`）。

**条件 `ReqPersists false q1` 不能去掉。** `HFWit.dev_kept_open` 给出一个执行：第一个请求先后带有 `Connection: close` 与 `Connection: keep-alive` 两行，nginx 保持连接并接受两个请求，而 HF 的服务器一旦取走第一个请求，就不能继续取走第二个。它不表示 HF 的服务器必然取走第一个（IV-F84）。

**这个条件是精确的（IV-F85）。** `NgxTwoHF.ngx_two_taken_iff`：其他前提固定时，`ReqPersists false q1` 当且仅当存在这样的 HF 运行。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - IV-VI-D 的 [IV270](iv-vi-d.md#iv270) 列出的前四项迁移需求已经证明：字节到达、取走请求、继续读取的条件、多步对应一步。
   - `MayGoOn` 的两个合取项由 `ReqPersists false q1` 一个前提得到，`c = false` 不另作假设。
   - nginx 内部的可信前提没有减少，仍是 [IV269](iv-vi-d.md#iv269) 的冻结清单。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** [IV269](iv-vi-d.md#iv269) 的全部，加上本轮的条件：`Continuous`、`ReqPersists false q1`。给定执行仍是调用者语义中的执行，不是一次给定的 C 执行。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在上述条件下，nginx 对两个相继请求的读取符合 HF 对 RFC 9112 §6.3、§9.3、§9.3.2 请求方向的规定：从连接的第一个字节开始，逐个确定消息的长度，按到达次序取走，允许保持时从剩余的字节继续。

<a id="iv271"></a>
## IV271：对应范围

| 项目 | nginx 一侧 | HF 一侧 |
| --- | --- | --- |
| 执行 | `NgxTwo.TwoExec`，满足 `Continuous` | `SRun d sfresh h` |
| 角色 | 源服务器 | `k_proxy d = false`；限额、级别、是否支持持久连接、超时条件任意 |
| 请求 | `ser_ok`，两个都被接受 | `Took q1`、`Took q2` |
| 起点 | 第一个请求之前的 `e_k0` 不计入 | 连接的起点 `sfresh` |
| 响应 | 不涉及 | 没有回答：`s_said`、`s_out` 为空 |

真实的 nginx 先回答第一个请求，再读取第二个。HF 允许读取与回答以任意次序交错，所以没有回答的运行是合法的请求方向运行。它不表示 nginx 不回答，也不说明回答是否正确。

<a id="iv272"></a>
## IV272–IV274：到达、取走与剩余输入

| HF 步骤 | nginx 中对应的内容 | 定理 |
| --- | --- | --- |
| `W_arrive` | 调用者语义的每一步，读入多少就到达多少，可以为空 | `hf_step`、`hf_star` |
| `W_take (Took q1)` | 第一个请求被接受的状态 | `hf_take`、`tt_take1` |
| 剩余输入 | 接受位置之后已收到的字节，也就是第二段运行的初始输入 | `tt_rest1` |
| `W_take (Took q2)` | 第二个请求被接受的状态 | `tt_take2` |
| 剩余输入 | 第二个接受位置之后已收到的字节 | `tt_rest2` |

nginx 经过许多步才读完一个请求，HF 用一步取走。取走发生在 nginx 接受请求的那个状态，此前的步骤都只是到达。

<a id="iv275"></a>
## IV275、IV276：继续读取的条件

HF 规定取走 `q1` 之后可以继续读取，当且仅当 `MayGoOn false q1 c`，即 `c = false` 且 `ReqPersists false q1`。`c` 是 HF 读取关系自己给出的关闭标志。

`persists_goes_on` 从 `ser_ok q1` 与 `ReqPersists false q1` 推出两项。`H1Ser.ser_roundtrip` 说明 `ser q1` 的读取带有标志 `negb (persistent 1 …)`，`HFPersist.persists_iff` 说明 `ReqPersists` 恰好使它为 `false`。

这个条件只加在迁移定理中，`ngx_two_requests` 与它的连续版本没有收窄。

<a id="iv277"></a>
## IV277、IV278：读取前缀与请求记录

`taken_requests` 把两边并列：

- HF 的读取关系 `Sequence` 在到达的字节上依次得到 `q1`、`q2`；
- `q1`、`q2` 占用的字节恰好是 `ser q1`、`ser q2`（`ReqOctets`），`s_all h = ser q1 ++ ser q2 ++ s_in h`；
- nginx 的两个接受位置就是这两段的末尾；
- nginx 得到的请求与 HF 取走的请求满足 `NgxHF.Corresponds`。它只比较 nginx 保留的字段，不是记录相等，见[观察范围](iv-vi-d.md#observe)。

`taken_only` 从另一个方向说明：如果到达的字节不超过 `ser q1 ++ ser q2`，那么 HF 服务器的任何运行，**凡是取走**的第 `i` 个请求，都是 `q1`、`q2` 中的第 `i` 个，至多相差字段值中连续空格的写法（`req_sim`）。它不说明一定会取走，也不适用于后面还有预读字节的情形（IV-F84）。

<a id="iv279"></a>
## IV279：见证

| 定理 | 内容 |
| --- | --- |
| `HFWit.two_taken` | 带正文 `abc` 的 `POST` 与其后的 `GET`。全部前提成立；对任意非代理配置，HF 取走两个请求，没有剩余字节，仍可继续读取 |
| `HFWit.dev_exec`、`HFWit.dev_kept_open` | 两行 `Connection` 的偏差。D6 的结论仍然成立；到达字节不超过两个请求的 HF 运行，一旦取走第一个请求就停止读取 |

第二个见证中的 C 记录按需要选取，没有为它另外执行 C 函数。两个见证的被调函数都是函数模型。它们都是模型中的计算，没有在真实软件上运行。

<a id="iv280"></a>
## IV280：HF 义务的状态

| HF 义务 | 状态 | 依据或原因 |
| --- | --- | --- |
| 请求按到达次序从连接起点逐个读取 | **满足**，两个请求，在本轮条件下 | `ngx_two_taken` |
| 每个请求占用的字节与剩余的字节 | **满足**，同上 | `taken_requests` |
| 请求内容 | **满足**，按 `Corresponds` 的观察范围 | `taken_requests` |
| 持久连接上继续读取 | **条件性**：需要 `ReqPersists false q1` | `persist_needed`：对任意 HF 服务器都是必要条件 |
| 收到 `close` 之后不再处理请求（§9.6） | **已知偏差** | 单行 `close` 时 nginx 关闭（`NgxConn.ngx_keep_close_one`）；先一行 `close`、后一行 `keep-alive` 时继续（`dev_kept_open`） |
| 第一个正文未完全到达，或为分块编码 | 未覆盖 | IV-VI-D 的范围 |
| 任意数量的请求 | 未覆盖 | 只有两个；归纳步骤需要给定执行的版本 |
| 第二个请求之后是否继续 | 未覆盖 | HF 一侧由 `ReqPersists false q2` 决定，没有与 nginx 的决定比较 |
| 响应及其次序，响应中的 `close` | 未覆盖 | 没有响应发送的实现语义 |
| 拒绝，以及出错之后的字节 | 未覆盖 | 只含被接受的请求 |
| 关闭连接的动作 | 未覆盖 | 没有关闭路径的实现语义 |
| 代理角色、多连接、完整 `JRun` | 未覆盖 | 本轮不要求 |

**关于偏差的三个层次：**

| 命题 | 状态 |
| --- | --- |
| nginx 调用者模型存在接受两个请求的执行 | 已证（`dev_exec`、`dev_kept_open`） |
| HF 取走该请求之后不能继续取走第二个 | 已证（`persist_needed`、`dev_kept_open`） |
| 真实 nginx 的任意对应 C 执行都有此行为 | **未证** |

这是实现模型与 HF 之间的差异，它本身不能推出请求走私或其他安全性质被违反。

**哪些义务不能由现有实现行为推出？** 目前确定的只有一条：nginx 的保持连接决定不能推出 `ReqPersists`，因此“收到 `close` 后不再处理请求”不能作为 nginx 的一般性质使用。其余未覆盖的项目是缺少证据，不表示存在偏差。

**向 IV-VI-F 转移 HS 性质时的缺口。** `HSJoint.hs_conn_no` 以两端的运行 `JRun` 为前提。本轮只给出服务器一侧的 `SRun`。`HFConn.lift_server` 可以把服务器运行放进 `JRun`，条件是客户端已写出这些字节。因此下一步需要一条写出 `ser q1`、`ser q2` 的客户端运行，请求方向不需要响应的实现证据。这一步随后由 [IV-VI-F](iv-vi-f.md) 证明。

**检查。** `scripts/check-iv-life.sh` 检查 219 条定理没有公理。HF、HS 与实现语义 1.0 的定义都没有修改。本轮没有改动 C 证明。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 双请求执行对应 HF 服务器运行 | `NgxTwoHF.ngx_two_taken` | `TwoExec`、`TwoRepr`、`Continuous`、`Calls`、三条 C 合同、`ser_ok`、`Short`、`ReqPersists false q1`、`k_proxy d = false` |
| 请求记录、消费区间与 nginx 的请求 | `NgxTwoHF.taken_requests` | 上一条的结论，`TwoConform` |
| 由 `ReqPersists` 得到 `MayGoOn` | `NgxTwoHF.persists_goes_on` | `ser_ok` |
| 继续读取必须有 `ReqPersists` | `NgxTwoHF.persist_needed` | 任意 HF 服务器运行 |
| 上一条件是充要的 | `NgxTwoHF.ngx_two_taken_iff` | 与 `ngx_two_taken` 相同，去掉 `ReqPersists false q1` |
| HF 运行凡是取走的，都是这两个请求 | `NgxTwoHF.taken_only` | `ser_ok`；到达的字节不超出两个请求 |
| 前提可以同时成立 | `HFWit.two_taken` | 函数模型 |
| nginx 与 HF 的偏差 | `HFWit.dev_kept_open` | 函数模型；C 记录为选取 |

## 下一步

IV-VI-F 把 HS 的请求方向结论转移到上述执行，见 [`iv-vi-f.md`](iv-vi-f.md)。
