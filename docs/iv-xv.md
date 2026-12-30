# IV-XV：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步

本阶段回答：一个独立的 HTTP/1.1 客户端，经过 nginx 代理，访问 nginx 源站，三者对消息边界、消费、归属与转发的看法会不会出现 SD 2.0 意义下的失步？

在写明的执行域内不会。结论对任意长的执行成立，包括流水线请求、部分读取、连接复用、提前响应、中断的转发、代理自己的响应，以及客户端或代理中途关闭。证明分两步：

1. **上游连接与代理内部**：只用两个 nginx 角色的事实，不涉及客户端（IV1200–IV1211）。
2. **整条链路**：接上一个自己生成请求、自己读取响应、自己判断归属的客户端（IV1212–IV1230）。

结论是关于函数模型的，不是关于 C 程序的。没有运行过真实软件。代码在 `implementations/pair/`（库 `IVPair`），检查脚本是 `scripts/check-iv-pair.sh`。

## 一、结论与前提

| 定理 | 结论 |
| --- | --- |
| `PairSafe.pair_safe` | 第一步：两个 nginx 的行为不构成 `TRUnits.Desync_u` |
| `WholeSafe.whole_safe` | 第二步：客户端与两个 nginx 的行为合在一起，不构成 `TRUnits.Desync_u` |
| `WholeSafe.whole_core`、`WholeSafe.whole_backed` | 五条核心与 `Backed` 的十一项都成立 |
| `WholeSafe.whole_right` | 客户端自己数出的归属，与代理的归属是同一个请求 |
| `WholeSafe.whole_seen` | 每个事实都进入了判断，没有遗漏 |

前提只有下面几条，都不涉及双方是否一致：

- 两个 nginx 的函数合同（`ReqAgree.Contracts`）、代理配置的 `Host` 非空、只在客户端期待时才请求 100（`RespAgree.Expecting`），与 DELTA-II 相同；
- 执行域 `ClientRun.Domain_w`：DELTA-II-B 的 `ReuseAgree.Domain`，加上客户端发出的字节数上限；
- 组合的步骤要求代理的正文计数不溢出（`NgxReadsAs.Small`，IV-O600）。

核心、消息边界一致、归属正确、行为完整、源站继续读取（`Reads_on`，已由 DELTA-F13 删除），**都不是前提**，也没有藏在步骤或域的定义里。

安全定义没有新写：`Core`、`Backed`、`Desync_u` 与桥梁 `TRHistMade.five_enough_u` 都是 SD 2.0 原有的，事实与行为使用 DELTA 冻结的 `PairSD.Said`、`PairSD.Did`。

## 二、为什么没有直接套用 `DeltaReuse.no_desync_any`

逐条核对过，它的前提在 nginx 接 nginx 上不能满足：

| 前提 | 障碍 | 编号 |
| --- | --- | --- |
| 事实类型 `ifact` 与 `Laid` | 只有前、后两条固定的连接，放不下 DELTA 的事实 | IV-O441 |
| 上游请求“代表”哪个客户端请求 | 需要客户端写出的消息作为事实。第一步没有客户端，这些归属只能丢掉，而它们正是要证明的内容 | DELTA-O23 |
| 写方放弃的请求 | 没有规则，要另用 `DeltaGiveUp` | IV-O442 |
| 行为的定义 | 它自己的 `Did_h` 不是 DELTA 冻结的 `PairSD.Did` | — |

所以按同样的方法，直接在 `CommFacts.cfact` 上证明了一条通用定理。`PairLined.Lined` 是 15 条关于事实的条件，不提任何实现：同一编号的消息起点相同、不同编号的消息没有公共字节、读到的都是写过的、回答的编号唯一等。`PairLined.no_desync_lined` 说明满足它们就没有失步。两步的安全结论都是它的实例。其他实现只要给出 `cfact`，就可以使用它。

## 三、第一步：上游连接与代理内部

`PairInst.pair_lined` 证明 DELTA 的任意历史满足 `Lined`。其中需要新证明的一点是**部分读取的请求从哪里开始**：源站还没有读完时，状态里没有这条请求的起点记录。`PairPlace.read_start` 说明同一个请求在任意两个时刻的起点相同，`PairPlace.reads_meet` 说明有公共字节的两次读取属于同一个请求。

客户端在这一步没有任何事实（`PairSafe.client_silent`），所以它的结论不涉及客户端是否同意代理读到的边界。

## 四、第二步：客户端

客户端就是 HF 的 `HFClientConn`，没有为这个证明改动。它随时可以发请求，不必等前面的响应；分段写出；按 RFC 9112 从到达的字节中自己读出响应，响应不完整时也能读到一半；由自己的计数 `c_owner` 决定响应属于哪个请求。

`ClientRun.wstep` 把它与 DELTA 的组合接在一起。双方只通过字节联系：客户端收到的是代理写出的前面一部分；代理能读的是客户端写出的字节。去掉客户端之后，就是 DELTA 的执行（`ClientRun.wrun_joint`），所以 DELTA 的定理可以直接使用。

### 归属从哪里来

`ClientRun.client_facts` 只读客户端自己的事件与状态。检查脚本确认：它的依赖中没有两个 nginx 模型的任何常量；代理一侧的 `PairFacts.jsays` 也没有客户端的任何常量。两边的编号相同是定理，不是定义。

证明的顺序是：

1. `ClientTexts.read_whole`、`ClientTexts.read_part`：nginx 写出的每种响应，客户端按 RFC 9112 读时，恰好在它的结尾结束；只到了一部分时，客户端知道没有完；
2. `ClientOwn.reads_all`：对任意执行归纳，客户端读走的第 `i` 条消息就是代理写的第 `i` 条，它的计数等于代理已写出的最终响应数。1xx 响应不占用请求，由客户端自己的规则得出；
3. `FrontReads.span_in`：代理读到的第 `j` 个请求，就是客户端生成的第 `j` 个，起点相同，不超过结尾，部分读取时也一样；
4. `WholeLined.whole_lined`：合在一起满足 `Lined`；
5. `WholeSafe.whole_right`：响应来自源站时，源站答复的那个请求，是代理由客户端的同一个请求生成的，而且客户端的那个请求已被完整读过。

`WholeSafe.client_reads` 说明客户端从不拒绝响应、不跳过响应，也不丢弃任何字节。

<a id="f14"></a>
## 五、行为覆盖（F14 的 IV 部分）

没有失步的结论，只有在行为没有漏掉时才有意义。DELTA 的各条覆盖定理（`joint/PairAll.v`、`joint/PairOctets.v`）合起来说明，已建模的通信行为都有 `cfact`；这里证明每个 `cfact` 都进入 SD 2.0 的行为与声明。两个 nginx 的部分是 `PairCover.all_shown`，客户端的部分是 `WholeSafe.client_shown`，合并为 `WholeSafe.whole_seen`；第一步的声明与行为都保留在整条链路中（`said_into`、`did_into`）。

| 事实 | 给出的声明与行为 |
| --- | --- |
| `Put` | 已写出的部分登记为写出；写完的为 `Over`，放弃或被关闭截断的为 `Cut`；请求带自己的编号，响应带它回答的请求 |
| `Got`、`Consumed` | 登记为读到，区分是否读完；响应逐字节登记归属 |
| `Written`、`Arrived`、`Delivered` | 每个字节都在一条已登记的消息中 |
| `Answer`、`Paired`、`Behalf`、`Source`、`SelfMade` | 回答、归属、代表、转发来源、代理自己的响应 |

下面几种事实在 SD 2.0 中没有单独的行为。不产生行为都有依据，而且各自的含义已经证明：

| 事实 | 依据 |
| --- | --- |
| `Quit` | SD 2.0 不表示“不再读”。已证明：此后任何时刻都不会出现读完的 `Got`；此前读到的部分都登记为没有读完。客户端放弃的响应同样成立，不论它之后还做什么 |
| `Decided` | SD 2.0 不表示“已决定、未读到”。已证明：写方在同一位置写完了这条消息，读完时另有 `Got` |
| `Dropped` | 丢弃的字节不属于任何消息。已证明：只发生在服务器滞留关闭时，都在已收下的输入之后；客户端没有丢弃 |
| `Generated` | 还没有写到连接上，读方看不到。已证明：都在某条 `Put` 中，写出后即登记 |
| `Shuts` | 已证明：此后不再写出；它截断的消息登记为 `Cut` |

**`k_stray`。** 映射不产生 `Stray`，原因已经证明，不只是没有规则：每条响应都有一个服务器已经读过（至少一部分）的请求（`PairCover.response_asked`）。

**`k_out`。** 映射只产生“没有离开 HTTP”。这里要区分两件事：客户端从不离开 HTTP 是证明的（`WholeSafe.client_stays`）；代理与源站没有离开，是因为 101 与 `CONNECT` 不在模型中，这是**模型范围**，不是关于 nginx 的结论。

## 六、非空与锐利性

- `WholeWit.whole_two`：客户端先发 `HEAD`，读完响应，再发带正文的 `POST`，两次都用同一条客户端连接与同一条上游连接。第一条响应的 `Content-Length` 是 5，但后面没有正文，客户端必须依靠自己的计数才知道。两次的读取、归属与来源都非空。
- `WholeWit.whole_sharp`：在这次执行中，如果客户端把第一条响应的一个字节算给第二个请求，其他都不变，就构成失步。所以结论对客户端的归属有约束。
- `PairSafe.two_sharp`：代理在上游连接上的归属也有同样的例子。

这两个反例是在行为集合中加入一条假设的行为，不是实现的执行。

## 七、没有覆盖的部分

| 内容 | 编号 |
| --- | --- |
| `NgxReadsAs.Small` 作为组合步骤的条件给出：代理的正文剩余计数加上余量不超过 63 位。它应当能由客户端发出的字节数上限推出，还没有证明 | IV-O600 |
| 一条客户端连接，一个客户端。多条连接与连接池没有模型 | IV-O601、DELTA-O35 |
| 客户端按严格文法发请求，并且请求在 `ReqMade.InDomain` 中。发送任意字节的客户端不在内 | DELTA-O14 |
| `PairLined` 与 HAProxy 接 nginx 使用的 `DeltaReuse` 是两条通用定理，没有合并 | IV-O602 |
| 源站、代理拒绝请求后的错误响应，HTTP/0.9 形式的请求 | DELTA-O32、DELTA-O34 |
| 分块的请求与响应、以关闭定界的响应 | DELTA-O16、DELTA-O33 |
| 101、`CONNECT` 隧道 | 模型范围 |
| 第二条及以后的上游连接：执行域内没有字节到达代理，不产生响应 | DELTA-O9、DELTA-O22 |
| 模型与 C 程序的对应 | 与 DELTA、IV-X 相同 |

源站模型只给出生成完整的响应；响应在代理或客户端一侧仍然可以只到一部分。

DELTA-O23（客户端没有模型）在本阶段的执行域内由第二步完成。

## 八、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1200 | — | 对照 `no_desync_any`，见第二节 |
| IV1201–IV1202 | `PairLined.v` | `Lined` 与通用定理 |
| IV1203–IV1206 | `PairPlace.v`、`PairInst.v` | 部分读取的起点；DELTA 的历史满足 `Lined` |
| IV1207–IV1209 | `PairCover.v` | 两个 nginx 的行为覆盖 |
| IV1210–IV1211 | `PairSafe.v` | 第一步的结论与例子 |
| IV1212–IV1213 | `FrontReads.v` | 代理读到的就是客户端写的 |
| IV1214–IV1215 | `ClientTexts.v` | 客户端对 nginx 响应的读取 |
| IV1216–IV1217 | `ClientRun.v` | 整条链路的执行；客户端的事实 |
| IV1218–IV1221 | `GoodText.v`、`ClientOwn.v` | 客户端的计数等于代理的编号 |
| IV1222–IV1223 | `WholeLined.v` | 整条链路满足 `Lined` |
| IV1224–IV1227 | `WholeSafe.v` | 核心、`Backed`、没有失步、归属、覆盖 |
| IV1228–IV1230 | `PairSmall.v`、`WholeWit.v` | 见证与锐利性 |

所有结果都封闭，没有 `Admitted`，没有公理。
