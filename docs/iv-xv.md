# IV-XV：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步

本阶段回答：一个独立的 HTTP/1.1 客户端，经过 nginx 代理，访问 nginx 源站，三者对消息边界、消费、归属与转发的看法会不会出现 SD 2.0 意义下的失步？

在写明的执行域内不会。结论对任意长的执行成立，包括流水线请求、部分读取、连接复用、提前响应、中断的转发、代理自己的响应，以及客户端或代理中途关闭。证明分两步：

1. **上游连接与代理内部**：只用两个 nginx 角色的事实，不涉及客户端（IV1200–IV1211）。
2. **整条链路**：接上一个自己生成请求、自己读取响应、自己判断归属的客户端（IV1212–IV1244）。

结论是关于函数模型的，不是关于 C 程序的。没有运行过真实软件。代码在 `implementations/pair/`（库 `IVPair`），检查脚本是 `scripts/check-iv-pair.sh`。

**验收：A（2026-12-30）。** IV-F600、IV-F601、IV-F602 关闭；DELTA-F14 的 IV 部分关闭；DELTA-O23 在本阶段的执行域内关闭。`WholeSafe.whole_safe` 冻结为第二个实现组合的安全定理，表述是：

> 在声明的 HTTP/1.1 函数模型、执行域及数值范围条件下，由独立 HF 客户端、nginx 代理和 nginx 源站组成的完整链路，对任意有限执行历史均不存在 SD 2.0 所定义的失步。

引用时要同时说明合法客户端、连接范围、消息定界方式与数值范围的限制，以及来源前提，见第一节与第七节。验收之后消除了 IV-O600（第八节）：定理的文字没有变，组合步骤少了一个条件，所以现在的定理比冻结时更强。

## 一、结论与前提

| 定理 | 结论 |
| --- | --- |
| `PairSafe.pair_safe` | 第一步：两个 nginx 的行为不构成 `TRUnits.Desync_u` |
| `WholeSafe.whole_safe` | 第二步：客户端与两个 nginx 的行为合在一起，不构成 `TRUnits.Desync_u` |
| `WholeSafe.whole_core`、`WholeSafe.whole_backed` | 五条核心与 `Backed` 的十一项都成立 |
| `WholeSafe.whole_right` | 客户端自己数出的归属，与代理的归属是同一个请求 |
| `WholeSafe.whole_seen` | 每个事实都进入了判断，没有遗漏 |
| `WholeBound.source_bound`、`WholeBound.whole_apart` | 每个转发行为都绑定到它自己的来源与请求；内容相同的两条响应也一样 |
| `ClientTold.octet_is`、`ClientTold.step_told` | 到达客户端的每个字节处于哪种状态；客户端的每一步产生哪些事实 |

前提只有下面几条，都不涉及双方是否一致：

- 两个 nginx 的函数合同（`ReqAgree.Contracts`）、代理配置的 `Host` 非空、只在客户端期待时才请求 100（`RespAgree.Expecting`），与 DELTA-II 相同；
- 执行域 `ClientRun.Domain_w`：就是 DELTA-II-B 的 `ReuseAgree.Domain`。冻结时还有客户端发出的字节数上限，已由 DELTA-O13-C 删去（第八节）；
- 源站的角色 `RespAgree.sized_origin` 由 DELTA 定义，响应正文的长度能放进 `off_t` 是这个角色自己的规则（DELTA-O13-D），见第八节。

代理一侧的计数条件已经消除（IV-O600），组合的步骤 `ClientRun.wstep` 不再对代理的状态提出要求。

核心、消息边界一致、归属正确、行为完整、源站继续读取（`Reads_on`，已由 DELTA-F13 删除），**都不是前提**，也没有藏在步骤或域的定义里。

安全定义没有新写：`Core`、`Backed`、`Desync_u` 与桥梁 `TRHistMade.five_enough_u` 都是 SD 2.0 原有的，事实与行为使用 DELTA 冻结的 `PairSD.Said`、`PairSD.Did`。

<a id="source"></a>
### 适用域与来源前提

本阶段以冻结的 SD 2.0 为基线。SD-2.1-A 正在研究从执行提取出的事实是否忠实（HTTP/3 的来源不能只由读取时序与流号推出）。本阶段只涉及 HTTP/1.1，不使用 HTTP/3 或 HTTP/2 的来源提取。这里的来源是这样来的：

| 事实 | 来自哪里 | 不是什么 |
| --- | --- | --- |
| 一条响应回答哪个请求（`Answer`，给出 `Made_at`） | nginx 模型在写出响应的那一步，记下当时处理的请求的编号（`NgxSide.e_no`） | 不是事后由响应的位置或读取进度推出的 |
| 转发的响应来自上游的哪一条（`Source`），或者由代理自己生成（`SelfMade`） | 代理模型在写出响应头部的那一步记下（`NgxProxy.p_src`） | 不是比较内容得到的 |
| 客户端把响应用于哪个请求（`Paired`，给出 `Used`） | 客户端自己的计数（`HFClientConn.c_owner`） | 不使用代理或源站的任何记录 |

所以，一方记下的来源与客户端的使用是两份独立的记录，两者一致是证明的（`WholeSafe.whole_right`）。但是，来源的记录本身是模型的一部分，下面几点是**前提，没有证明**：

- nginx 的 C 程序确实为当时处理的请求生成响应。模型没有“在处理一个请求时，写出为另一个请求生成的内容”这种行为，所以结论不排除它；
- 源站的响应内容由应用决定，模型只要求它是格式正确的响应。应用取错数据不在事实中，也不在判定中；
- 来源以整条消息为单位登记。转发时正文取自同一条上游响应是证明的（`PassOn.passed_on`）；源站内部各部分的取材没有区分。

如果 SD-2.1 改变 HTTP/1.1 的来源提取，需要重新核对这张表。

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
| `Quit` | SD 2.0 不表示“不再读”。已证明：此后任何时刻都不会出现读完的 `Got`；此前读到的部分都登记为没有读完。客户端放弃的响应同样成立，不论它之后还做什么，也不论响应的头部是否已经完整 |
| `Decided` | SD 2.0 不表示“已决定、未读到”。已证明：写方在同一位置写完了这条消息，读完时另有 `Got` |
| `Dropped` | 丢弃的字节不属于任何消息。已证明：只发生在服务器滞留关闭时，都在已收下的输入之后；客户端没有丢弃 |
| `Generated` | 还没有写到连接上，读方看不到。已证明：都在某条 `Put` 中，写出后即登记 |
| `Shuts` | 已证明：此后不再写出；它截断的消息登记为 `Cut` |

**`k_stray`。** 映射不产生 `Stray`，原因已经证明，不只是没有规则：每条响应都有一个服务器已经读过（至少一部分）的请求（`PairCover.response_asked`）。

**`k_out`。** 映射只产生“没有离开 HTTP”。这里要区分两件事：客户端从不离开 HTTP 是证明的（`WholeSafe.client_stays`）；代理与源站没有离开，是因为 101 与 `CONNECT` 不在模型中，这是**模型范围**，不是关于 nginx 的结论。

<a id="f600"></a>
### 转发与自产响应绑定到哪一个实例（IV-F600）

评审指出，覆盖条款原来只说“存在一个位置，登记了转发”，没有说这个位置就是编号所指的那条消息。现在 `PairCover.Shown` 的三条写明了编号与位置的关系：

| 事实 | 绑定的内容 |
| --- | --- |
| `Source i u m` | 登记的两个位置，分别是给客户端的第 `i` 条响应与上游第 `m` 条响应的起点；登记的请求，是第 `i` 条响应所回答的请求 `n` 的起点 |
| `Behalf u j n` | 登记的两个位置，分别是上游第 `j` 个请求与客户端第 `n` 个请求的起点 |
| `SelfMade i` | 登记的位置是第 `i` 条响应的起点，请求是它回答的那一个；同一个 `i` 没有 `Source` |

反方向也证明了：**登记在一个位置上的行为，只能来自这个位置上的那条消息**。`PairBound.passed_only` 说明，第 `i` 条响应的位置上登记的转发，来源与请求都只有一个。`PairBound.behalf_only`、`PairBound.own_only` 是另外两种事实的对应结论，后者说明自产响应的位置上没有任何转发。

内容相同的响应也分得开。`PairBound.passed_apart` 说明：两个转发行为，响应的位置相同，当且仅当来源的位置相同，当且仅当请求的位置相同。证明只用编号与位置，不比较内容，所以两条逐字节相同的响应仍然各有自己的来源。

整条链路的版本在 `WholeBound.v`（`source_bound`、`behalf_bound`、`own_bound`、`whole_apart`）。那里的请求位置，就是客户端自己写出第 `n` 个请求的位置。SD 2.0 的定义没有改动。

<a id="f601"></a>
### 客户端只收到响应的一部分时（IV-F601）

**结论：头部还没有完整时，字节只是到达并且被检查过，没有被消费，也没有归属，不产生 SD 2.0 的行为。** 这是证明的，不是约定。

`ClientTold.octet_is` 说明，到达客户端的每个字节恰好处于下面三种状态之一：

| 状态 | 条件 | 事实 | SD 2.0 行为 |
| --- | --- | --- | --- |
| 已读走 | 在客户端的读取位置之前 | `Arrived`、`Got`（读完）、`Consumed`、`Paired` | 读到、归属 |
| 读到一半 | 头部已完整，响应没有完 | `Arrived`、`Got`（`SoFar` 或 `GivenUp`）、`Consumed`、`Paired` | 读到（没有读完）、归属 |
| 只是到达 | 头部没有完整；或者响应已经完整，客户端还没有去读 | 这一时刻只有 `Arrived` | 头部没有完整时没有；响应已完整而未读走时，只有更早读到一半时登记的行为 |

对头部没有完整的情形，另外证明了四点：

1. **检查的结果只能是“还不够”**（`head_open`）。按 RFC 9112 的读取规则，客户端这时既不能读出响应，也不能拒绝；连接还开着时是等待，连接结束后是不完整。它的任何一步都不读走字节，也不改变下一条响应属于哪个请求。
2. **到这一时刻为止没有行为**（`head_open_none`）。在三方此前的全部行为中，没有一个是客户端读到这个字节，也没有一个把它归给某个请求。
3. **以后读到时不会漏掉**（`held_later`）。之后如果读出这条响应，登记的起点就是这些字节的起点，归属就是现在排在最前面的请求。
4. **放弃时有事实**（`quit_told`）。客户端关闭，或者连接在响应完整之前结束，只要还有没读走的字节，就产生 `Quit`。原来的定义要求头部已经完整，这次补上了头部不完整、以及响应完整但没有去读就关闭这两种情形。`Quit` 的结论仍然成立。

`WholeWit.open_whole` 给出一次具体执行：客户端只收到响应的前五个字节，所以这种状态不是空的。

**从客户端的行为到事实。** `whole_seen` 只说明已有的事实都进入判断。`ClientTold.step_told` 补上另一个方向，对客户端的每一步列出它产生的事实：

| 客户端的一步 | 产生的事实 |
| --- | --- |
| 收到字节 | `Arrived` |
| 发起请求 | `Put`、`Generated` |
| 写出字节 | `Written` |
| 读走一条响应 | `Got`、`Decided`、`Paired`，每个字节的 `Consumed` |
| 关闭 | `Shuts`；有没读走的字节时还有 `Quit` |
| 看到连接结束 | 有没读走的字节，而响应不完整时，`Quit` |
| 不再发新请求 | 没有。已证明这一步前后的事实完全相同 |
| 跳过一条被拒绝的响应、丢弃多余的字节 | 执行域内不会发生 |

响应读到一半不是单独的一步，而是到达之后的状态，由 `octet_is` 的第二行给出。

## 六、非空与锐利性

- `WholeWit.whole_two`：客户端先发 `HEAD`，读完响应，再发带正文的 `POST`，两次都用同一条客户端连接与同一条上游连接。第一条响应的 `Content-Length` 是 5，但后面没有正文，客户端必须依靠自己的计数才知道。两次的读取、归属与来源都非空。
- `WholeWit.whole_sharp`：在这次执行中，如果客户端把第一条响应的一个字节算给第二个请求，其他都不变，就构成失步。所以结论对客户端的归属有约束。
- `PairSafe.two_sharp`：代理在上游连接上的归属也有同样的例子。

这两个反例是在行为集合中加入一条假设的行为，不是实现的执行。

## 七、没有覆盖的部分

| 内容 | 编号 |
| --- | --- |
| 源站拒绝请求之后的执行（DELTA-III-B 的见证）还没有完整的 SD 2.0 判定，见第九节 | IV-O603、DELTA-F16 |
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

<a id="o600"></a>
## 八、代理正文计数的条件已消除（IV-O600）

`NgxReadsAs.Small` 说：nginx 正在按长度读一个请求的正文时，`l_d + l_p + l_rest <= MAXOFF - 9`，也就是正文结尾的位置在 63 位以内。验收时它写在 `ClientRun.wstep` 的 `WServer` 里，每一步之后都要求代理满足它。现在这个条件已经删去，也没有换成别的条件。

### 怎样消除的

原来的打算是对执行归纳，证明每个时刻都满足 `Small`。这条路走不通：和里包含缓冲区中请求之前的字节数，而两个 nginx 的合同没有限制它，所以现有的前提推不出 `Small`（这是对定义的核对，没有写成反例）。实际的做法是证明**读取的对应根本不需要它**：

| 步骤 | 结论 | 定理 |
| --- | --- | --- |
| 1 | 上限只在读分块正文的证明中用到（后来证明那里也不需要，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)）。按长度读的请求，不论后面还有多少字节，nginx 读出的请求都与原文对应，剩余的字节也相同 | `WireLen.wire_any`、`WireLen.request_len` |
| 2 | 从请求自己的起点算，`l_d + l_p + l_rest` 恰好等于请求原文的长度。证明把还缺的正文用任意字节补齐，再用第 1 步 | `BodyCount.length_ends` |
| 3 | 正在读的请求在哪里、是哪一个请求，都不需要计数的条件；只要求 nginx 没有拒绝它，也没有按分块读 | `BodyCount.ip_place`、`BodyCount.hand_klog` |
| 4 | 代理的执行满足第 3 步的要求 | `FrontReads.reads_len`、`FrontReads.phases_proxy` |

没有循环：头部的对应不引用当前状态的 `Small`，也不引用任何安全结论。随后 `Small` 从 `FrontReads.v`、`GoodText.v`、`ClientOwn.v`、`WholeLined.v` 与 `ClientRun.v` 中删去。`PairSmall.v` 只为逐步验证这个条件而写，已经删除，见证改用 DELTA 原来的执行 `PairTwo.two_exchanges`。检查脚本确认 `implementations/pair/` 的代码中不再出现 `Small`。

### 还留下什么

- **源站一侧的同名条件也已消除。** 它原来在 DELTA 的源站角色 `RespAgree.sized_step` 中，由 DELTA-O13 用同样的方法删去（[`delta-ii-a.md`](delta-ii-a.md#delta-o13)）。
- **客户端发出的总字节数的上限也已消除。** 它原来是 `Domain_w` 的第二部分，由 DELTA-O13-C 删去：代理移交给处理函数的请求都按长度读，这由代理的执行推出（`FrontReads.fitting_proxy`），不是新的前提。已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含。旧域的完整定义与包含证明在 `implementations/pair/WholeBefore.v`（DELTA-F25），`WholeBefore.whole_safe_before_O13BC` 给出旧域上的安全推论。`WholeSafe.whole_safe` 的文字没有改。
- **响应长度的范围是源站角色的规则，不再是单独的条件。** nginx 用 `off_t` 保存长度（`NgxOrigin.counted`，DELTA-O13-D、O13-E）。执行域里不再有数值条件。

<a id="o603"></a>
## 九、IV-O603：源站拒绝请求的回归对象

DELTA-III-B 给出了一次具体执行 `RefusedRun.refused_history`：源站还没有收完请求的正文就拒绝它，写出 400 并关闭；代理把这个响应转发给客户端。按照对该阶段的裁决（DELTA-F16），它由 IV 接收，作为拒绝行为扩展之后的回归对象，完整的 SD 2.0 判定由 IV 补充。

| 项目 | 内容 |
| --- | --- |
| 要回答的问题 | 这次执行的全部行为是否满足 SD 2.0 的核心与 `Backed`，是否构成 `TRUnits.Desync_u`。特别是：没有收完的请求、拒绝它的响应、代理随后的转发，三者的归属是否一致 |
| 现在有什么 | DELTA 证明了双方对这次交换的看法一致（`RefusedRun.refused_run_agrees`） |
| 为什么不能直接套用 | 源站的角色是 `Refused.refusing_origin`，不是本阶段使用的 `sized_origin`。`PairFacts` 的事实与 `PairInst.pair_lined` 都是对后者陈述的 |
| 完成条件 | 给出这次执行的 `cfact`，证明它满足 `PairLined.Lined`，或者说明哪一条不满足、为什么；再给出上面问题的结论 |
| 状态 | 已登记，尚未开始。DELTA-III-B 的代码合入之后进行 |

在完成之前，不能说拒绝之后的执行没有失步，也不能说它有失步。

## 十、任务与文件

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
| IV1228 | — | `PairSmall.v`，已随 IV-O600 删除 |
| IV1229–IV1230 | `WholeWit.v` | 见证与锐利性 |
| IV1231–IV1233 | `PairBound.v`、`WholeBound.v` | 转发与自产响应的实例绑定（IV-F600） |
| IV1234–IV1239 | `ClientTold.v`、`WholeWit.v` | 到达字节的状态、每一步产生的事实、头部不完整的见证（IV-F601） |
| IV1240 | `implementations/lifecycle/WireLen.v` | 按长度读的请求不需要总字节数的上限（IV-O600）；`wire_any`、`request_any` 对分块正文也成立（DELTA-O13） |
| IV1241–IV1243 | `implementations/lifecycle/BodyCount.v` | 正文在哪里结束；正在读的请求（IV-O600） |
| IV1244 | `NgxReadsAs.v`（DELTA 的 `origin_hand`） | 源站手里的请求，不带计数的条件 |
| — | `WholeBefore.v` | 删除两个总字节数上限之前的执行域，包含关系与旧域上的安全推论（DELTA-F25） |

所有结果都封闭，没有 `Admitted`，没有公理。
