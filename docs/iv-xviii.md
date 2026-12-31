# IV-XVIII：两个 SD 2.1 接口的对应（IV-O605 第一步），与拒绝响应的归属（IV-O608）

**裁决：A，限定两个接口的共同可表达域。** IV-O605 的第一步完成，第二步由 [IV-XX](iv-xx.md) 完成，IV-O605 在[限定范围](iv-xx.md#o605)内关闭；IV-O608 关闭；IV-O607 由 [IV-XIX](iv-xix.md) 关闭；IV-O606 保持开放。

SD 2.1 对 HTTP/1.1 的正式接口是 `TRLinks.pledge1`，IV-XVI 的结论在流式执行的专用接口 `ConnSide.conn_side` 上。本阶段证明：**同一条连接两个接口都能表达时，两者的裁决相同**，并且 nginx + nginx 中，交换满足 [`Closed_out` 完成条件](#closed-out)的连接确实能写成 `pledge1` 的执行。

这不是全面迁移。还没有写完、被截断或以关闭定界的响应不在内，见[第四节](#rest)。

## 一、IV-O605 第一步：结论

| 定理 | 内容 | 条件 |
| --- | --- | --- |
| `PledgeSame.same_verdict` | 同一条连接，`conn_side` 有失步，当且仅当 `pledge1` 有失步。两个方向都成立，有失步时也成立 | `PledgeSame.Same_seen`：两边看到的是同一批通信事件，响应都已写完，没有离开 HTTP，并且[没有不属于任何消息的到达字节](#loose)（`ss_loose`） |
| `OverConn.over_expressed` | 一条满足 `Lined` 与 `Firm` 的连接，如果全部内容是一串已完成的交换，就存在 `TRMade1.RRun` 的执行与它所见相同，且 `pledge1` 没有失步 | `OverConn.All_over`、`OneConn.Talk` |
| `OverNgx.ngx_expressed` | 上一行对 nginx + nginx 成立，包括客户端一侧和上游一侧的连接 | 域内；`Closed_out` 与 `Keeps`，见下 |
| `OverLink.same_relay` | 中间隔着代理时，各条连接合起来的裁决也相同。对任何来源登记都成立，登记是错的也一样 | 每条连接都满足 `Same_seen`，包括 `ss_loose` |
| `OverHops.ngx_hops` | 上一行对 nginx + nginx 成立：历史上的 `TRLink.Link_desync` 与各条 `pledge1` 合起来的裁决相同；用 IV-XVI 的登记时没有失步 | 两条连接的交换都满足 `Closed_out` 完成条件；`Keeps` |
| `OverWit.over_two`、`OverHops.hops_two` | 两次交换的具体执行满足全部条件。用正确的登记没有失步；用错误的登记（`LinkWit.wrong_links`）有失步，`pledge1` 也这样判 | 具体执行 |

`hops_two` 说明这个一致不是两个空结论相等。

### 条件的含义

| 条件 | 含义 | 为什么需要 |
| --- | --- | --- |
| `Same_seen` | 哪些请求与响应写在什么位置、读到哪里、为哪个请求而作、用于哪个请求，两边逐项相同；响应都已写完，没有离开 HTTP；没有不属于任何消息的到达字节（`ss_loose`，[见下](#loose)） | 比较的是对同一次执行的裁决。它不说这些内容是对的，也不提声明、行为或失步 |
| `Closed_out` | 每个写完的请求，要么已被完整读走，要么读取方已确定它在哪里结束；每个请求都有最终响应；每条响应都被完整读走（[见下](#closed-out)） | 交换的完成条件。不涉及归属是否正确，也不要求连接关闭 |
| `Keeps` | 后面还有交换时，前一个请求允许持久连接，前一个响应存在保持连接的读法 | RFC 9112 的一条连接上，只有这样才能有下一次交换。nginx 写出 keep-alive 的响应满足它（`OverText.final_goes`） |

`Closed_out` 与 `Keeps` 是前提，不是对任意历史证明的性质。对代理到源站的连接，还有一个条件：代理写给源站的请求须是严格的（`OverNgx.Writes`，含在 `asked_on` 中）。HF-X 的客户端只写严格的请求；这个条件以前隐含在执行域里（DELTA-O63）。`pledge1` 一侧的执行使用允许持久连接、确定结尾按 `Must` 处理的端点配置；这是构造出的执行的参数，不是对 nginx 配置的限制。

<a id="closed-out"></a>
**`Closed_out` 完成条件的准确内容。** 它由三项组成，对象是连接上的交换：

- **请求（`co_asked`）**：每个完整写出的请求，在某个时刻满足下面两支之一。
  1. `Got … Complete`：服务器一方已经把它从头到尾读走。
  2. `Decided`：服务器一方已经确定这个请求在哪里结束，而且位置与写出时相同，但它的字节可以还没有全部读走。例如头部已经读到、长度已经确定，正文仍有一部分没有读。
- **响应（`co_got`）**：每条写出的响应都被客户端一方完整读走，这一项没有 `Decided` 的分支。
- **作答（`co_answered`）**：每个完整写出的请求都有最终响应，并登记了这条响应为哪个请求而作。

所以它不能读成“每个请求都已被完整读走”，也不能读成“TCP 连接已经关闭”。保持打开、随时可以再写下一个请求的连接同样能满足它。本报告说到这个条件时，统一写作“交换满足 `Closed_out` 完成条件”。`Decided` 这一支在 `pledge1` 中对应 `Bound_in`：读取方受自己的定界约束，必定把这个请求读到那个位置为止。

<a id="loose"></a>
**`Same_seen` 的适用限制：`ss_loose`。** `Same_seen` 除了要求事件逐项对应，还要求连接的两个方向上，每个已经到达的字节都是对方生成的，并且落在某条写出的消息之内。

- **为什么是限制**：`pledge1` 的执行里没有“不属于任何消息的字节”这种事件，表达不了它；`conn_side` 能表达（`ConnSide.Loose_c`），这样的字节被用掉时自己就算失步。因此含有这种字节的执行不在 `same_verdict` 的范围内，不能由 `pledge1` 没有失步推出 `conn_side` 没有失步。
- **为什么与安全有关**：多余的字节被读取方当作消息的一部分，正是请求走私与响应走私关心的情形。把两个接口的对应用于另一个实现时，必须先单独证明它的执行中没有这种字节，不能把这一条当作记号上的细节略过。
- **nginx 实例中怎样得到**：它不是 `OverNgx.ngx_expressed` 的前提，而是由执行推出的。`Lined` 的 `li_made` 说到达的字节都是生成过的，`Firm` 的 `fm_cover` 说生成的字节都落在写出的某条消息之内；`OverConn.over_seen` 由这两条得到 `ss_loose`。这两条对域内的每段历史成立，分别是 `WholeSafe.whole_lined`，以及 `WholeConn.firm_down`、`WholeConn.firm_up`。它们依赖 IV-XV 的执行域，包括按严格文法发送请求的客户端；发送任意字节的客户端不在内。

## 二、怎样证明

1. **观察对应**：`Same_seen` 逐项给出事件的对应。由此两个接口的每个行为互相给出；接口中一方说得更细（流式接口还有中间时刻的行为），细出的部分不改变裁决。
2. **构造执行**：nginx 写出的响应按请求编号分组，得到一串交换（`OverText.answered_exch`）；这串交换是 HF 连接的执行，再加上每个字节的来源与使用，就是 `RRun` 的执行（`OneConn.talk_spoken`）。
3. **合成两跳**：用 SD 2.1 冻结的 `TRRelay.relay_is` 把裁决分为各条连接自己的失步与取材错误，逐项对应。

`PledgeSame`、`OneConn`、`OverConn`、`OverLink` 不使用任何实现的常量。失步的定义、`pledge1` 与 `TRRelay` 都是 SD 2.1 冻结的，没有修改，也没有增加 SD 接口。

## 三、IV-O608：拒绝响应的归属

IV-XVII 登记的缺口是：源站第一次检查请求就拒绝时，可能没有 `Got` 事实，于是没有 `Made_at`，与它有关的归属判断不会触发。

缺少的只是“这个请求从哪里开始”。源站自己的状态里有它：请求在连接上首尾相接，手上的请求从上一个完整读走的请求的结尾开始（`RefusedStood.stood`）。这个位置只从源站的状态计算，不取自代理。

| 定理 | 内容 |
| --- | --- |
| `RefusedStood.stood_put` | 这个位置，就是代理写出的同一编号的请求的起点。这是证明的结果，不写在事实的定义里 |
| `RefusedStood.all_lined`、`RefusedStood.all_core`、`RefusedStood.all_backed`、`RefusedStood.all_safe` | 补上这种事实之后，`Lined`、五项核心与 `Backed` 仍成立，没有 SD 2.0 的失步 |
| `RefusedStood.stood_adds` | 新增的行为只有源站响应的 `Made_at`，原有的行为一项不少 |
| `RefusedStood.page_made` | 源站的每条响应，包括每个拒绝，都有 `Made_at`，指向与它同编号的请求 |
| `RefusedStood.page_checked` | 域内任何执行中，只要那个请求已经写出至少一个字节，把响应的任何一个字节算给另一个请求，就构成失步 |

四个问题现在的回答：

| 问题 | 回答 |
| --- | --- |
| 执行是否属于 `RDom` | 与 IV-XVII 相同，没有缩小执行域 |
| 拒绝之前是否已经产生 `Got` | 仍然不一定。补上的事实是从起点到起点、零字节的读取，只说明源站停在哪里 |
| 是否能够建立 `Made_at` | 能，对源站的每条响应都成立 |
| 安全定理实际检查了哪些事实 | 原有的全部，加上每条响应为哪个请求而作 |

**补上的事实不说明源站读过这个请求，也不说明没有读过。** 需要“拒绝之前确实读取了字节”的结论，仍只能用于有非空 `Got` 的执行（例如 `RefusedWit.header_begun`）。

`refused_safe` 保留不变，`all_safe` 是在更多事实上的同一结论，仍登记在 SD 2.0 下。

<a id="rest"></a>
## 四、没有证明的

| 编号 | 内容 | 影响 |
| --- | --- | --- |
| `ss_loose` 不成立的执行 | 有到达的字节不属于任何写出的消息，见[第一节](#loose) | 两个接口的对应不适用；`pledge1` 表达不了这种执行，只能用 `conn_side` 判定 |
| IV-O605 第二步 | 还没有写完、被截断、或以关闭定界的响应；以及离开 HTTP 的连接 | 本阶段不包含。未写完与被截断的响应由 [IV-XX](iv-xx.md) 接到正式接口；以关闭定界的响应与离开 HTTP 的连接不在模型里 |
| IV-O605 第二步 | `OverHops` 的对应在 `TRRelay.Relay_desync` 上，没有把各条 `RRun` 执行合成一个 `TRLink.JRun`，即没有证明存在一个符合时间先后的共同排列 | 本阶段不包含；[IV-XX](iv-xx.md) 构造了满足因果约束的 `JRun` 执行，不声称保持实际先后 |
| IV-O607 | 拒绝之后接上独立的客户端，以及代理自己的拒绝 | 不在本阶段，由 [IV-XIX](iv-xix.md) 完成，已关闭 |
| IV-O606 | C 程序一层的来源对应 | 与 IV-XVI 相同，结论只在函数模型上 |

是否需要 SD 为流式执行增加接口，由 IV-XX 回答：写出中的响应不需要；响应到齐之前的使用需要，SD 研究线为此增加了 `TRPart1`，已批准为 SD 2.1 在 HTTP/1.1 上的正式扩展接口。

## 五、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1268–IV1269 | `PledgeSame.v` | 观察对应；单条连接裁决相同 |
| IV1270 | `OverLink.v` | 隔着代理时裁决相同 |
| IV1271、IV1277 | `OverHops.v` | nginx + nginx 的两跳；正确与错误登记的见证 |
| IV1272 | `OneConn.v`、`OverConn.v` | 一串交换是 `RRun` 的执行；交换满足 `Closed_out` 完成条件的连接能写成它 |
| IV1273 | `OverText.v` | nginx 写出的响应按请求分组 |
| IV1274–IV1275 | `OverNgx.v` | nginx + nginx 的两种连接 |
| IV1276 | `OverWit.v` | 条件能同时满足 |
| IV1278–IV1281 | `RefusedStood.v` | IV-O608 |

文件都在 `implementations/pair/`，由 `scripts/check-iv-pair.sh` 检查。`OneConn` 与 `OverConn`、`OverText`、`OverNgx` 使用 `implementations/delta/` 中关于交换排列的定义，不使用其中关于 HAProxy 的结论。
