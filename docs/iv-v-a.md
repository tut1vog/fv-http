# IV-V-A：读方接口补全（IV161–IV170）

TD-Σ v0.4 向 IV 提出四项需要（PR 586 第 8 节）。用户决定重新打开 IV，只做其中两项：每次接受都消费输入（MI-1），nginx 接受的结果与字节到达方式无关（MI-2）。请求的写出（MI-3）与跳过字节的读取语义（MI-4：记录中报文结束的位置早于实际消费到的位置）不在本轮。

**结论：两项都已证明，没有修改任何冻结的语义定义。** 新结论在 `implementations/interfaces/` 的两个文件中，不加载参考解析器、Profile、SD 或 TD 的任何文件。

验收的三个问题：

1. **消除了哪些具体的实现符合性假设？** 两条。“接受的请求严格消费输入”，nginx 与 HAProxy 都不再需要假设。“nginx 接受的结果不依赖分段”，也不再需要假设；N8u2 缩小为拒绝、HTTP/0.9 与结果的存在。
2. **哪些新结论可以直接引用？** 见 [IV170](#iv170) 的清单。
3. **哪些限制来自实现语义，哪些来自使用者自己的要求？** 见 [剩余限制](#limits)。

## IV161：语义已有的长度保证

| 实现 | 冻结时已有 | 缺少 |
| --- | --- | --- |
| nginx | 剩余字节是输入的末尾（`IVBoth.ngx_leaves`）；空行在缓冲区之内（`empty_in`） | 正文的结尾不早于起点，且起点大于 0 |
| HAProxy | 剩余字节的长度等式（`HapFinal.reports_rest`）；头部段至少一个字节（`HapState.head_bound`，`StagesOk` 的一项） | 把两者合起来 |

都不需要新的底层证明。

<a id="iv162"></a>
## IV162：nginx

`IVConsume.ngx_consumes`：`ngx_accepts w x rest` 时，`rest` 严格短于 `w`。它没有前提，对任意配置、任意的函数关系都成立。

理由：头部段以空行结束，空行至少占一个字节；正文从空行之后开始，三种正文的读取位置都不会后退。

<a id="iv163"></a>
## IV163：HTTP/0.9

nginx 接受 HTTP/0.9 请求时，结果是 `RsAcc09`，只有请求行的观察，没有正文，也没有剩余字节。因此“剩余字节变短”对它没有意义，它也不在 `ngx_accepts` 之内。

语义能说的是 `IVConsume.ngx_line09`：请求行在输入的某个位置结束，这个位置大于 0，不超过输入长度。

使用者如果把 HTTP/0.9 也算作接受，需要自己规定它之后剩下什么。语义没有替使用者选择。

<a id="iv164"></a>
## IV164：HAProxy

`IVConsume.hap_consumes` 覆盖一般的 `Reports`：等待时改写过、撤销后重新解析过的请求都包括在内。`hap_quiet_consumes` 是没有改写与撤销的情形，它不需要撤销规则。

剩余字节是否就是输入的末尾，仍是另一个问题：有改写时需要 `hap_leaves_past` 的条件。严格变短不需要它。

<a id="iv165"></a>
## IV165：接口、非空与审计

- 文件：[`IVConsume.v`](../implementations/interfaces/IVConsume.v)；
- 非空：nginx 有 `IVBoth.ngx_leaves_used`；HAProxy 的具体运行在标签机的构建里（`MachFinal.in_one`、`in_pieces`），与核心构建不能一起加载，这一点与 IV-IV 相同；
- 审计：`scripts/check-iv-clients.sh`，全部封闭，没有公理。

<a id="iv166"></a>
## IV166：`Settled` 需要什么

`Settled`：两次接受的输入是同一条流的两个开头时，观察与正文相同，并停在这条流的同一个字节。

冻结时的 `result_det` 要求两次运行的头部行、正文、剩余字节已经相同，还要求查找虚拟服务器只能成功、`allow_connect` 的值唯一。审计的结果是：

| 前提 | 需要吗 | 理由 |
| --- | --- | --- |
| 头部行相同 | 不需要，已证明 | IV167 |
| 正文与剩余字节相同 | 不需要，已证明 | IV168 |
| 配置唯一 | 不需要 | 它决定接受还是拒绝；已经接受时，`obs_state` 说明观察是请求行与头部行的函数 |
| 输入由字节组成 | 不需要另外写出 | 接受的请求必然如此（`accepted_octets`） |
| `Calls`：单次调用的合同 | 需要 | 函数模型都满足（`IVNgxSemCall.g_calls`） |

<a id="iv167"></a>
## IV167：头部行

`IVSettled.hrun` 在整条流上逐行调用头部行解析函数，不涉及缓冲区。`hstar_hrun`：调用者读到头部段结尾的任何一次运行，不论读了几次、等待几次、缓冲区清空或搬移几次，保存的头部行与结尾位置都等于 `hrun` 的结果。

证明只用实现自己的函数模型。候选一侧已有类似的定理（`CallerHeader.header_caller`），它以参考解析器为对照，不能在这里使用。

<a id="iv168"></a>
## IV168：正文

| 正文 | 内容 | 结束位置 |
| --- | --- | --- |
| 没有 | 空 | 空行之后 |
| 定长 `n` | 起点之后的 `n` 个字节 | 起点加 `n` |
| chunked | `kdec` 逐字节读出的数据 | `kdec` 停下的位置 |

`body_fun` 给出三种情形。chunked 的关键是 `kstar_kdec`：正文过滤器分几次调用、每次取走多少数据、什么时候重置缓冲区，都不改变 `kdec` 的结果。它不需要长度上限，也不需要字节范围。

<a id="iv169"></a>
## IV169：请求

- `Reading W x r`：流 `W` 读作一个请求，观察与正文是 `x`，之后是 `r`。这个定义里没有调用者、没有读取次数、没有缓冲区；
- `reading_fun`：至多一个 `x` 与 `r`；
- `accepted_reading`：每个接受的请求都是它的输入的读法，把输入延长之后仍然是；
- `ngx_settled`：由以上三条得到 `Settled`。

`ngx_settled_models` 代入函数模型，对任意一个固定的配置成立，只要求头部处理函数的表与模块开关一致。`ngx_settled_used` 是一个具体的流：`ex_post` 之后不论接什么字节、怎样到达，只要被接受，就是那一个请求，剩下 `GET` 与后面的字节。

<a id="iv170"></a>
## IV170：引用清单

引用时要保留“前提”一列。前提都写在定理里，不是另外的说明。

| 需要 | 定理 | 前提 | 适用范围 |
| --- | --- | --- | --- |
| 剩余严格变短 | `IVConsume.ngx_consumes` | 没有 | nginx，带头部的接受 |
| | `IVConsume.ngx_line09` | 没有 | nginx，HTTP/0.9：只说请求行结束在大于 0 的位置 |
| | `IVConsume.hap_consumes` | `IncOk`、撤销规则 `UNDO` | HAProxy，一般 `Reports`，含改写与撤销 |
| | `IVConsume.hap_quiet_consumes` | `IncOk` | HAProxy，`QuietReports` |
| 剩余是输入的末尾 | `IVBoth.ngx_leaves` | 没有 | nginx，带头部的接受 |
| | `IVBoth.hap_leaves` | `IncOk`、`QuietOk` | HAProxy，`QuietReports` |
| | `IVBoth.hap_leaves_past` | `IncOk`、`UNDO`；消息的结尾不早于 `m` | HAProxy，一般 `Reports` |
| 同一条流的两次接受相同 | `IVSettled.ngx_settled` | `Calls` | nginx，带头部的接受，任意一个固定的配置 |
| | `IVSettled.ngx_settled_models` | `RunTable` | 同上，被调用的函数取函数模型 |
| | `IVBoth.hap_settled` | `IncOk`、`QuietOk` | HAProxy，`QuietReports` |
| 接受的请求是流的读法 | `IVSettled.accepted_reading` | `Calls`；延长后的输入仍由字节组成 | nginx，带头部的接受 |

两点说明：

- `accepted_reading` 给出的是延长后的输入上的 `Reading` 关系。它不说明延长后的输入有一次新的接受运行；运行的存在仍属于 N8u2；
- `ngx_settled` 中的两次接受用同一个配置。它对每个固定的配置成立，不比较不同配置之间的行为。

这些结论使用使用者自己定义的 `Leaves`、`Settled`、`Consumes`。使用者可以照原样引用，也可以在自己的文件里重述。重述不是同一个内核里的定理链：IV 不导入使用者的文件，适配由使用者负责。

**N8u2 剩余的部分**（登记在 [`pc-evidence.tsv`](pc-evidence.tsv)）：

- 任意字节流都有一个完成的运行；
- 两次运行中有一次是拒绝，或是 HTTP/0.9 请求时，结果相同；特别是没有排除一次接受、另一次拒绝。

<a id="limits"></a>
## 剩余限制

**来自实现语义：**

- 只比较两次接受。一次接受、另一次等待或拒绝时没有结论；接受与否还取决于配置；
- HAProxy 的 `Settled` 只覆盖没有改写、没有撤销的运行，要求等待时没有留下 Connection 标志。这不只是“没有改写”；
- 结论关于实现语义。落到 C 程序，nginx 以 N8h 等为条件，HAProxy 以 H8k1、H8k4、H8k5 等为条件；
- 不说明程序终止，也不说明每个输入都有结果；
- 两份语义都只描述一个请求。nginx 的合同从缓冲区起点的新请求开始；“下一个请求从剩余字节读起”没有作为定理给出。

**来自使用者的要求：**

- 反复读取直到读完，是使用者自己的定义。`Consumes` 保证它每次用更短的输入，不保证实现就是这样读下一个请求；
- 存在一次完整的读取，不能由唯一性推出；唯一性只说至多一个；
- 是否把 HTTP/0.9 算作接受，以及它之后剩下什么；
- 使用者如果需要拒绝也唯一，或需要接受与否与分段无关，就需要重新打开 N8u2 的其余部分；
- 请求怎样写给上游（MI-3），等待 TD-Σ v0.5 的 TDS76；
- 跳过字节的读取语义（MI-4）：报文在 `m` 结束而读方消费到 `c`，`m < c`。暂缓；
- 同一个连接上的多个请求是另一个问题，不属于 MI-1 至 MI-4，也没有启动。

## 收尾：IV-F51、IV-F52 与重新冻结

- IV-F51：MI-4 原来误写成“同一连接上的多个请求”。现在按 TD-Σ 的原义改正，两个问题分开登记；
- IV-F52：引用清单逐条写明前提，并说明 `accepted_reading` 的含义。

**IV 重新冻结（2026-12-23）。** 不继续扩大 N8u2，不启动新的底层 C 证明。以后仍由候选的具体需求重新打开。
