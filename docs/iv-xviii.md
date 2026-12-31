# IV-XVIII：两个 SD 2.1 接口的对应（IV-O605 第一步），与拒绝响应的归属（IV-O608）

**裁决：待评审。** 建议：IV-O605 的第一步完成，第二步保持开放；IV-O608 关闭；IV-O607 保持开放。

SD 2.1 对 HTTP/1.1 的正式接口是 `TRLinks.pledge1`，IV-XVI 的结论在流式执行的专用接口 `ConnSide.conn_side` 上。本阶段证明：**连接已经结束、两个接口都能表达时，两者的裁决相同**，并且 nginx + nginx 中满足条件的连接确实能写成 `pledge1` 的执行。

这不是全面迁移。还没有写完、被截断或以关闭定界的响应不在内，见[第四节](#rest)。

## 一、IV-O605 第一步：结论

| 定理 | 内容 | 条件 |
| --- | --- | --- |
| `PledgeSame.same_verdict` | 同一条连接，`conn_side` 有失步，当且仅当 `pledge1` 有失步。两个方向都成立，有失步时也成立 | `PledgeSame.Same_seen`：两边看到的是同一批通信事件 |
| `OverConn.over_expressed` | 一条满足 `Lined` 与 `Firm` 的连接，如果全部内容是一串已完成的交换，就存在 `TRMade1.RRun` 的执行与它所见相同，且 `pledge1` 没有失步 | `OverConn.All_over`、`OneConn.Talk` |
| `OverNgx.ngx_expressed` | 上一行对 nginx + nginx 成立，包括客户端一侧和上游一侧的连接 | 域内；`Closed_out` 与 `Keeps`，见下 |
| `OverLink.same_relay` | 中间隔着代理时，各条连接合起来的裁决也相同。对任何来源登记都成立，登记是错的也一样 | 每条连接都满足 `Same_seen` |
| `OverHops.ngx_hops` | 上一行对 nginx + nginx 成立：历史上的 `TRLink.Link_desync` 与各条 `pledge1` 合起来的裁决相同；用 IV-XVI 的登记时没有失步 | 两条连接都已结束 |
| `OverWit.over_two`、`OverHops.hops_two` | 两次交换的具体执行满足全部条件。用正确的登记没有失步；用错误的登记（`LinkWit.wrong_links`）有失步，`pledge1` 也这样判 | 具体执行 |

`hops_two` 说明这个一致不是两个空结论相等。

### 条件的含义

| 条件 | 含义 | 为什么需要 |
| --- | --- | --- |
| `Same_seen` | 哪些请求与响应写在什么位置、读到哪里、为哪个请求而作、用于哪个请求，两边逐项相同；响应都已写完，没有离开 HTTP | 比较的是对同一次执行的裁决。它不说这些内容是对的，也不提声明、行为或失步 |
| `Closed_out` | 每个请求都被完整读走并有最终响应，每条响应都被完整读走 | 这就是“已经结束”。不涉及归属是否正确 |
| `Keeps` | 后面还有交换时，前一个请求允许持久连接，前一个响应存在保持连接的读法 | RFC 9112 的一条连接上，只有这样才能有下一次交换。nginx 写出 keep-alive 的响应满足它（`OverText.final_goes`） |

`Closed_out` 与 `Keeps` 是前提，不是对任意历史证明的性质。`pledge1` 一侧的执行使用允许持久连接、确定结尾按 `Must` 处理的端点配置；这是构造出的执行的参数，不是对 nginx 配置的限制。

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
| IV-O605 第二步 | 还没有写完、被截断、或以关闭定界的响应；以及离开 HTTP 的连接 | 本阶段不包含；未写完与被截断的响应由 [IV-XX](iv-xx.md) 完成，待评审。以关闭定界的响应与离开 HTTP 的连接不在模型里 |
| IV-O605 第二步 | `OverHops` 的对应在 `TRRelay.Relay_desync` 上，没有把各条 `RRun` 执行合成一个 `TRLink.JRun`，即没有证明存在一个符合时间先后的共同排列 | 本阶段不包含，由 [IV-XX](iv-xx.md) 完成，待评审 |
| IV-O607 | 拒绝之后接上独立的客户端，以及代理自己的拒绝 | 不在本阶段，由 [IV-XIX](iv-xix.md) 完成，待评审 |
| IV-O606 | C 程序一层的来源对应 | 与 IV-XVI 相同，结论只在函数模型上 |

是否需要 SD 为流式执行增加接口，由 IV-XX 回答：写出中的响应不需要；响应到齐之前的使用需要，SD 研究线为此增加了 `TRPart1`，已批准为 SD 2.1 在 HTTP/1.1 上的正式扩展接口。

## 五、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1268–IV1269 | `PledgeSame.v` | 观察对应；单条连接裁决相同 |
| IV1270 | `OverLink.v` | 隔着代理时裁决相同 |
| IV1271、IV1277 | `OverHops.v` | nginx + nginx 的两跳；正确与错误登记的见证 |
| IV1272 | `OneConn.v`、`OverConn.v` | 一串交换是 `RRun` 的执行；已结束的连接能写成它 |
| IV1273 | `OverText.v` | nginx 写出的响应按请求分组 |
| IV1274–IV1275 | `OverNgx.v` | nginx + nginx 的两种连接 |
| IV1276 | `OverWit.v` | 条件能同时满足 |
| IV1278–IV1281 | `RefusedStood.v` | IV-O608 |

文件都在 `implementations/pair/`，由 `scripts/check-iv-pair.sh` 检查。`OneConn` 与 `OverConn`、`OverText`、`OverNgx` 使用 `implementations/delta/` 中关于交换排列的定义，不使用其中关于 HAProxy 的结论。
