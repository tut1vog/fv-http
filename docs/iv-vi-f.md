# IV-VI-F：把 HS 的请求方向安全性质转移到 nginx（IV281–IV290）

IV-VI-E 把给定的 nginx 双请求执行对应到 HF 服务器的运行。本轮给出合法的客户端运行，把两端合成一条 `HFConn.JRun`，再引用 `HSJoint.hs_conn_no`，并把结论写回**由 nginx 执行构造的观察**。

**结论：** 观察 `ngx_obs us e` 由客户端的文本 `us` 与 nginx 的执行 `e` 构造，不提到 HF 状态，也不提到 HS 的结论。

```text
第一层  NgxTwoSafe.ngx_two_safe_drained
  E 的全部前提 ∧ c_persist c ∧ Drained(e)
    ⟹ ∃ h, JRun c d jfresh (client_two q1 q2, h)
         ∧ conn_obs (client_two q1 q2) h = ngx_obs [ser q1; ser q2] e
         ∧ ¬ ChainSmuggling (ngx_obs [ser q1; ser q2] e) 0

第二层  NgxTwoSafe.ngx_two_safe
  E 的全部前提 ∧ Client c k (arrived e) ∧ us 是 k 写出与待写的文本
    ⟹ ∃ h, JRun c d jfresh (k, h) ∧ conn_obs k h = ngx_obs us e
         ∧ ¬ ChainSmuggling (ngx_obs us e) 0
```

- **第一层**没有剩余输入（`Drained`，此时 HF 一侧 `s_in h = []`）。客户端运行由 `client_two_run` 构造，不是假设。
- **第二层**允许 nginx 已经读入第二个请求之后的字节。这时另外要求一条合法的客户端运行，它写出的内容覆盖实际到达的**全部**字节。

**这是一跳的结论。** 它只涉及客户端与 nginx 之间的一条连接，说明 nginx 接受的每个请求恰好是客户端写出的一个请求。它不涉及 nginx 前面的代理，也不涉及 nginx 转发给后端的请求。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - IV-VI-E 留下的缺口已经补上：第一层的客户端运行与 `JRun` 都由定理给出。
   - HS 的观察与 nginx 执行的观察相等是定理（`writers_same`、`readers_same`），不是定义。
   - nginx 内部的可信前提没有减少。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** [IV269](iv-vi-d.md#iv269) 的全部，`Continuous`，HF 路线上的 `ReqPersists false q1`，以及第二层的 `Client`。详见 [IV290](#iv290)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在上述条件下，nginx 接受的两个请求与客户端依次写出的两个请求一一对应，起点与占用的字节都相同，也就是 RFC 9112 §6.3 与 §9.3 的请求边界在这一跳上得到遵守。因此 HS 意义下的请求走私不会出现在这些执行中：没有一个被接受的请求起点不在某次写出的起点，或占用了那次写出以外的字节，也没有两个请求取自同一次写出。次序与区间的完全相等由 `readers_at` 给出，比 HS 的性质更强。

<a id="iv281"></a>
## IV281：迁移的执行域

| 来源 | 前提 |
| --- | --- |
| IV-VI-D6 | `TwoExec`、`TwoRepr`、`Continuous`、被调函数合同 `Calls`、三条 C 合同、`ser_ok q1`、`ser_ok q2`、`Short`，以及 [IV269](iv-vi-d.md#iv269) 的冻结清单 |
| IV-VI-E | `k_proxy d = false`、`ReqPersists false q1` |
| 本轮，第一层 | `c_persist c = true`，即客户端支持持久连接；`Drained e` |
| 本轮，第二层 | `Client c k (arrived e)`：`k` 是 HF 客户端从连接起点出发的运行，还没有收到响应，也没有见到服务器的 FIN（`c_end k <> EFin`，由 HS-O44 加入；没有响应时服务器还没有关闭写侧，所以不缩小本轮的范围），写出的内容以 `arrived e` 开头；`us` 是它的各段文本 |

HF 的客户端可以在收到响应之前连续写出多个请求。没有收到响应只说明这条运行停在请求方向，不表示 nginx 没有回答。

<a id="iv282"></a>
## IV282–IV284：客户端运行与 `JRun`

| 定理 | 内容 |
| --- | --- |
| `client_two_run` | HF 客户端从连接起点写出 `ser q1`、`ser q2` 的运行。`ReqPersists false q1` 保证第一个请求没有说 `close`，所以可以写第二个 |
| `drained_arrived` | 没有剩余输入时，实际到达 nginx 的字节恰好是 `ser q1 ++ ser q2` |
| `arrived_same` | 一般情形下，nginx 收到的字节 `arrived e` 与 HF 服务器运行收到的 `s_all h` 相同 |
| `joint` | 客户端写出的内容覆盖服务器收到的内容时，`lift_client` 与 `lift_server` 把两端合成一条 `JRun` |

`arrived e` 只由 nginx 执行计算：第一段运行收到的字节，加上第二段新读入的字节。

<a id="iv285"></a>
## IV285–IV287：由实现得到的观察

| 观察中的内容 | 来源 |
| --- | --- |
| 第 `i` 个写方区间 | 客户端第 `i` 段文本的起点与长度（`writers`） |
| 第一个读方区间 | nginx 第一段运行的接受位置，减去连接开始之前的 `e_k0` |
| 第二个读方的起点 `second_at` | nginx 进入第二个请求时，已收到的字节数减去缓冲区中剩余的字节数 |
| 第二个读方的长度 | nginx 第二段运行的接受位置，减去此前已消费的部分 |

读方只取自 nginx 的状态，不看客户端的文本。如果 nginx 的边界有错，两边的区间就会不同。`SafeWit.obs_can_fail` 说明这个观察**可以**出现走私：其中选取的状态让第二个请求从第一个请求的最后一个字节开始，`ChainSmuggling` 成立。这些状态是直接写出的，不是某条运行到达的。

**写方是客户端已经开始的请求（IV-F87）。** `conn_obs` 按 `c_out k ++ c_left k` 划分写方区间，所以 `ngx_obs us e` 的写方也包括已经开始、可能尚未全部写出的请求。与 nginx 两次接受对应的两个请求则确实已经完整写出：`accepted_written` 证明 `Written k 0`、`Written k 1`，`c_out k` 以 `ser q1 ++ ser q2` 开头，并且只保留已写出请求的观察 `HSJoint.conn_obs_out` 同样没有走私（`HSJoint.hs_conn_out_no`）。

`writers_same` 与 `readers_same` 证明，这两组区间就是 `HSJoint.conn_obs` 中的写方与读方。

<a id="iv288"></a>
## IV288：转移

`ngx_two_safe` 依次使用 `ngx_two_taken`、`joint`、上面的两个等式与 `HSJoint.hs_conn_no`。HS、HF 与实现语义 1.0 的定义都没有修改。

**同一结论还有一条不经过 HF 的路线。** `ngx_two_safe_direct` 只用 IV-VI-D6 的连续版本，直接证明 `¬ ChainSmuggling (ngx_obs (ser q1 :: ser q2 :: us) e) 0`，不需要 `ReqPersists false q1`，也不需要客户端运行。两条路线的区别如下：

| | 经过 HF（`ngx_two_safe`） | 直接（`ngx_two_safe_direct`） |
| --- | --- | --- |
| 结论 | 该观察没有走私，**并且**它就是一条合法 HF 连接运行的观察 | 该观察没有走私 |
| `ReqPersists false q1` | 需要 | 不需要 |
| 合法的 HF 客户端 | 给出或要求 | 不涉及 |
| 写方边界的来源 | HF 客户端的文本 | **给定**：前两段指定为 `ser q1`、`ser q2` |
| 是否适用于 IV-VI-E 的偏差执行 | 否 | 是 |

**直接证明的写方条件（IV-F88）：**

- 它不需要合法的 HF 客户端，但仍然需要给定正确的写方文本划分。
- 它没有证明：对同一段字节，另一个写方的任意划分也安全。
- 尾部 `us` 是任意的，来源与合法性没有验证。
- 因此它**不能**概括为“nginx 对任意输入或任意客户端都不会发生请求走私”。

所以，`ReqPersists` 是“nginx 的执行符合 HF 连接语义”的条件，不是“请求边界没有错位”的条件。

<a id="separation"></a>
### 协议符合性与边界安全的分离（IV-F89）

> 在当前双请求模型中，存在不符合 HF 持久连接义务、同时满足指定写方边界下 SD 1.0 请求安全性质的执行。

依据是 `SafeWit.dev_safe`：先 `close` 后 `keep-alive` 的执行中，对任意非代理的 HF 服务器都不存在对应的运行，而 `ngx_obs [ser q_dev; ser q_next] e` 没有走私。结合 `ngx_two_taken_iff`，在这个执行域内：

| 命题 | 状态 |
| --- | --- |
| 存在对应的 HF 服务器运行，当且仅当 `ReqPersists false q1` | 已证（`ngx_two_taken_iff`） |
| 指定写方边界下，边界安全总成立 | 已证（`ngx_two_safe_direct`） |
| 有执行不满足前者而满足后者 | 已证，模型见证（`dev_safe`） |

所以在这个执行域内，满足所考察的 HF 连接义务**不是**请求边界安全的必要条件。这个结论不推广到其他义务、其他执行域或组合系统。

<a id="iv289"></a>
## IV289：见证与适用边界

| 定理 | 内容 |
| --- | --- |
| `SafeWit.two_safe` | 带正文 `abc` 的 `POST` 与其后的 `GET`，没有剩余输入。第一层的全部前提成立 |
| `SafeWit.ahead_safe` | nginx 另外读入了第三个请求的前 5 个字节。客户端运行写出三个请求，覆盖这 5 个字节；观察中有三个写方、两个读方。第二层的全部前提成立 |
| `NgxTwoSafe.close_no_more` | 第二个请求带有 `close` 选项时，HF 的客户端不会在其后写出任何字节。如果这时 nginx 还收到了后续字节，满足 `Client` 的运行**不存在**，第二层不适用 |
| `SafeWit.dev_safe` | IV-VI-E 的偏差执行（先 `close` 后 `keep-alive`）。HF 没有对应的运行，但它的 `ngx_obs` 同样没有走私 |
| `SafeWit.obs_can_fail` | 观察可以失败，见上文 |

剩余的字节没有被删除，也没有默认它们来自合法客户端：不能覆盖时，HF 路线不给出结论。`dev_safe` 说明 IV-VI-E 的已知偏差不违反本轮的安全性质；它**不**说明这个偏差在有代理的系统中没有影响。

见证都是模型中的计算，被调函数是函数模型，没有在真实软件上运行。

<a id="iv290"></a>
## IV290：证明链的实际覆盖范围

| 环节 | 状态 | 依据 |
| --- | --- | --- |
| 1. C 代码到调用者语义 | 分段的存在性结论；给定执行与 C 记录的对应是**前提** | [IV269](iv-vi-d.md#iv269) |
| 2. 调用者语义到双请求的内容与边界 | 已证，对每个给定的执行 | `ngx_two_requests_continuous` |
| 3. 双请求到 HF 服务器运行 | 已证，当且仅当 `ReqPersists false q1` | `ngx_two_taken_iff` |
| 4. HF 服务器运行到两端运行 | 已证；有剩余输入时，客户端运行是**前提** | `ngx_two_safe_drained`、`ngx_two_safe` |
| 5. 两端运行到 HS 安全性质 | 已证，引用已有定理 | `HSJoint.hs_conn_no` |
| 6. HS 的结论到实现观察 | 已证，两个观察相等 | `writers_same`、`readers_same` |

**剩余的可信前提：**

- 第 1 环的冻结清单：执行与 C 记录相符、外部函数合同、控制路径、两套工具链之间的对接。因此这**不是**关于任意 nginx C 执行的定理。
- 客户端写出的字节按次序、无丢失地到达 nginx。
- 第二层的客户端运行。

**没有覆盖的内容：** 代理角色与转发后的请求，nginx 与前后端组成的链；响应方向；拒绝、分块编码、正文未全部到达；第三个及以后请求的接受；多连接；内存安全、终止性与并发安全。SD 1.0 的结论没有推广到 SD-II。

**对下一步的评估。** nginx 的本阶段研究到此闭合，不再继续深入 nginx 内部。三个候选方向的代价与收益如下：

| 方向 | 能增加什么 | 主要代价 |
| --- | --- | --- |
| HAProxy | 第二个独立实现；两者组合后才能讨论代理与后端之间的请求走私 | 缺少同一连接上复用的证据（`HeadRead`、IV-O205-1） |
| 多请求 | 把“两个”推广为任意数量 | 归纳步骤需要给定执行的版本；对安全结论没有新的边界类型 |
| 响应语义 | 响应与请求的对应 | 没有任何响应发送的实现语义，需要从头建立 |

评审决定优先推进 HAProxy（IV-VII）。当前结论只有一跳，而请求走私的主要场景是两个实现对同一段字节的理解不同。两个实现各自满足边界安全，并不能推出组合安全：代理转发、重新序列化、实际写出与后端输入之间的对应需要另外建立。

**检查。** `scripts/check-iv-life.sh` 检查 248 条定理没有公理。本轮没有改动 C 证明。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 没有剩余输入时的安全性质 | `NgxTwoSafe.ngx_two_safe_drained` | IV-VI-E 的前提，`c_persist c = true`、`Drained e` |
| 允许剩余输入的安全性质 | `NgxTwoSafe.ngx_two_safe` | IV-VI-E 的前提，`Client c k (arrived e)`，客户端的文本 |
| 不经过 HF 的同一结论 | `NgxTwoSafe.ngx_two_safe_direct` | IV-VI-D6 连续版本的前提；写方的前两段给定为 `ser q1`、`ser q2` |
| 被接受的两个请求均已完整写出 | `NgxTwoSafe.accepted_written` | `ngx_two_safe` 或 `ngx_two_safe_drained` 的结论 |
| 不符合 HF 而边界安全的执行 | `SafeWit.dev_safe` | 函数模型；C 记录为选取 |
| HF 客户端写出两个请求 | `NgxTwoSafe.client_two_run` | `c_persist c = true`、`ser_ok`、`ReqPersists false q1` |
| 两端运行合成一条连接运行 | `NgxTwoSafe.joint` | 任意 HF 客户端与服务器运行，写出覆盖到达 |
| nginx 的两个消费区间 | `NgxTwoSafe.readers_at` | IV-VI-D6 连续版本的前提 |
| 说了 `close` 的客户端不再写 | `NgxTwoSafe.close_no_more` | `ser_ok` |
| 前提可以同时成立 | `SafeWit.two_safe`、`SafeWit.ahead_safe` | 函数模型 |

## 下一步

IV-VI 在此闭合。下一阶段是 IV-VII（HAProxy 的实现符合性与请求安全），从 IV-VII-A 开始：头部读取的前提 IV-O190-1，与连接复用 IV-O205-1。
