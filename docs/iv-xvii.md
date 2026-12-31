# IV-XVII：源站拒绝请求之后的 SD 2.0 判定（IV-O603）

**裁决：A，限定源站拒绝子任务。** IV-O603 关闭。当时保持开放的 IV-O608、IV-O607 后来分别由 [IV-XVIII](iv-xviii.md) 与 [IV-XIX](iv-xix.md) 关闭。结论登记在 SD 2.0 下。

nginx 源站拒绝 nginx 代理写出的请求、返回错误页并关闭连接时，代理与源站之间、以及代理内部的转发，**没有 SD 2.0 的失步**（`RefusedLined.refused_safe`）。五项核心与 `Backed` 也都成立。

这对源站可以拒绝的每一次执行都成立，不只对 DELTA 给出的那一次。DELTA 的见证 `RefusedRun.refused_history` 是它的一个实例（`RefusedWit.refused_told`），部分读取、错误响应与随后的关闭都保留在事实里。

**没有包括的**：真正的客户端怎样使用这个错误响应（IV-O607）。**包括但说得更少的**：拒绝之前没有读取事实的执行也在执行域内，结论成立，但其中错误响应的归属没有被检查（IV-O608）。见第四节。

## 一、结论

| 定理 | 内容 |
| --- | --- |
| `RefusedLined.refused_lined` | 历史中每个时刻的通信事实合在一起，满足 `PairLined.Lined` 的十五项条件 |
| `RefusedLined.refused_core`、`RefusedLined.refused_backed` | SD 2.0 的五项核心与 `TRTwice.Backed` 成立 |
| `RefusedLined.refused_safe` | 不构成 `TRUnits.Desync_u` |
| `RefusedWit.refused_told` | DELTA 的拒绝见证在执行域内，具有下一节列出的全部事实，上面三项对它成立 |
| `RefusedWit.refused_sharp` | 同一段历史，把错误页的第一个字节算给另一个请求，就构成失步 |

失步的定义、核心与 `Backed` 都是冻结的 SD 2.0，没有修改。`PairLined` 的通用定理与 IV-XV 使用的相同，没有为拒绝另写一套。

### 前提

执行域是 `RefusedFacts.RDom`：

| 条件 | 含义 |
| --- | --- |
| `rd_run` | nginx 代理与可以拒绝的源站 `Refused.refusing_origin` 的联合执行，任意长 |
| `rd_reach` | 代理的客户端请求处于 `ReqAgree.Reach`，与 IV-XV 相同 |

错误页的长度能放进 `off_t` 原来也是条件（`rd_paged`），现在是源站角色自己的规则（DELTA-O13-E，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)），已从 `RDom` 删去。

另有两个 nginx 的函数合同、`Host` 非空、100 的条件，与 IV-XV 相同。拒绝发生在哪里、用哪条规则，不是前提。

## 二、见证里保留的事实

DELTA 的见证：客户端发一个 `GET`，其中一行头部恰好 8192 个字节。代理接受它，转发时在冒号后多写一个空格，成为 8193 个字节。源站的缓冲区装满时这一行还没有结束，于是以 400 拒绝。双方对消息在哪里结束没有分歧，分歧是这一行是否过长。

`refused_told` 中的 `k` 是拒绝之前的时刻，`M` 是历史的末尾：

| 事实 | 内容 |
| --- | --- |
| 部分读取 | 时刻 `k`，源站已读到请求 0 的前 `z` 个字节，`z > 0`，请求没有完（`Got … SoFar`） |
| 从未读完 | 任何时刻都没有哪个请求被源站完整读走 |
| 错误响应 | 时刻 `M`，错误页完整写出，编号是响应 0，为请求 0 而作 |
| 代理读取 | 代理完整读到这个响应，并归给请求 0 |
| 转发 | 代理给客户端的响应 0 来自它，内容完整写出 |
| 放弃与关闭 | 源站放弃请求 0（`Quit`），并关闭了连接（`Shuts`） |

由此得到的行为：错误页的每个字节都用于请求 0；它是在源站读请求 0 时生成的（`Made_at`）；转发绑定到客户端的那个请求（`Passed`）。

**部分读取的事实为什么不能只看末尾。** 拒绝之后，源站的状态不再说明它读到了哪里（`RefusedFacts.half_none`）。这条事实只在拒绝之前的时刻存在，所以判断建立在整段历史上，而不是最后一个状态。`RefusedWit.header_begun` 证明：处于头部中的 nginx 一定已经取用了请求的字节，所以拒绝前这条事实确实存在。

## 三、证明

| 步骤 | 依据 |
| --- | --- |
| 拒绝把执行分成两段，之前是 IV-XV 已证的执行，之后源站不再读请求、不再给响应 | DELTA 的 `Refused.joint_split` |
| 拒绝之后源站关于请求的事实，拒绝之前都已有 | `RefusedFacts.tail_reads` |
| 代理对每个响应的读取，与源站给出的一致，拒绝也不例外 | DELTA 的 `RefusedReads.refused_reading`、`all_gave` |
| 事实随历史增长而保留；关闭之后写方的事实不再改变 | `RefusedFacts.r_says_grows`、`RefusedLined.r_shut_for_ever` |
| 合成 `Lined` | `RefusedLined.refused_lined` |

`r_says_grows` 保留的是说过的事实。只到一部分的读取，后来变为读完或放弃，不改变已经说过的内容。

## 四、范围与遗留

| 编号 | 内容 | 影响 |
| --- | --- | --- |
| IV-O607 | 结论到代理写给客户端的响应为止，没有接上独立的客户端（`ClientRun`），也没有包括代理自己拒绝客户端请求的执行（`BothRefuse`） | 已由 [IV-XIX](iv-xix.md) 关闭。本阶段的定理不能说明“客户端、nginx、nginx 在拒绝之后没有失步”。IV-XV 的 `whole_safe` 与 IV-XVI 的 `whole_sd21` 仍不含拒绝 |
| IV-O608 | 拒绝之前可能没有任何时刻登记了源站对这个请求的读取，见下表 | 本阶段的结论成立，但没有检查这个错误响应的归属。已由 [IV-XVIII](iv-xviii.md) 关闭：它补上了请求起点的事实，每个拒绝响应的归属都受检查；“服务器读过这个请求”仍没有推广到拒绝 |

<a id="o608"></a>
### IV-O608：四个问题要分开

下面说的是本阶段的 `RUpto` 与 `refused_safe`。补上起点之后的回答见 [IV-XVIII](iv-xviii.md) 第三节。

一次拒绝可以在源站第一次检查请求时就发生，例如过长的请求行一次到齐。这时要分别回答：

| 问题 | 回答 |
| --- | --- |
| 执行是否属于 `RDom` | 属于。`RDom` 不要求拒绝之前有读取事实 |
| 拒绝之前是否已经产生 `Got` | 不一定。`Got` 只在某个时刻源站处于这个请求之中、并且已经取用了它的字节时产生。处于头部或之后的阶段时一定有（`RefusedWit.header_begun`）；还在请求行时没有证明 |
| 是否能够建立 `Made_at` | 只有存在 `Got` 时才能。`Made_at` 要指出响应生成时服务器正在读的请求从哪里开始，这个位置来自 `Got`。没有 `Got` 时，声明 `Answers` 同样没有 |
| 安全定理实际检查了哪些事实 | 见下 |

没有 `Made_at` 时，对这个错误响应：

- 仍然检查：它的边界（`Put` 与 `Got`）、是否到此为止（`Then_`）、代理用到的字节是否都由源站写出；
- 没有检查：它的字节用于哪个请求是否正确（`D_consumption`、`DA_other`），以及它被转发时来源请求是否正确（`DA_passed`、`DA_own`）。这几条都以 `Made_at` 为前提，缺少它就不会触发。

`Lined` 另外说明源站记下的编号与代理的计数一致（`li_paired`），但这不是 SD 2.0 的失步判断。

**缺少读取事实，不等于已经证明没有发生读取。** 模型在请求行阶段拒绝时，源站可能已经看过这些字节，只是没有一个时刻把它登记为 `Got`。

其余与 IV-XV 相同：只在函数模型上成立；一条上游连接上的归属由 `Up k` 区分；不含分块、以关闭定界的响应、101 与隧道。源站响应与错误响应的正文长度小于 $2^{63}$ 是源站角色自己的规则（DELTA-O13-D、O13-E）。

拒绝规则本身的依据见 [`delta-iii-b.md`](delta-iii-b.md#delta51)。模型允许一次拒绝，不表示程序在那里一定会拒绝。有的规则比程序宽，这里的结论对它们同样成立；如果程序有这些规则没有写到的拒绝，则不在结论之内。

**这不是漏洞。** 这次执行里，过长的请求被拒绝，连接随之关闭，没有字节被当作另一个请求。

## 五、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1262–IV1263 | `RefusedFacts.v` | 执行域；一步之内事实怎样变化；双方读取与写出的关系 |
| IV1264 | `RefusedLined.v` | 历史满足 `Lined` |
| IV1265 | `RefusedLined.v` | 五项核心、`Backed`、没有失步 |
| IV1266 | `RefusedWit.v` | 处于头部中的 nginx 已取用请求的字节 |
| IV1267 | `RefusedWit.v` | DELTA 的见证，以及误用时的失步 |

文件都在 `implementations/pair/`，由 `scripts/check-iv-pair.sh` 检查。
