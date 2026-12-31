# IV-XIV-D2-B：分块请求之后的连接（IV1063–IV1072）

**结果（用户评审：A，限定当前执行域，2026-12-30；裁决见[文末](#ruling)）。** IV-XIV-D2-A 中，分块请求是连接上的最后一个请求。现在它后面可以有任意有限个请求，每个请求按长度定界或分块，都在同一条保持的连接上。在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上：

1. **nginx 读完的第 n 个请求，就是 HAProxy 写出的第 n 个请求。** 两者的起点与终点相同，读完时 HAProxy 已经写完它，下一个请求从这个终点开始（`DeltaSeqAll.seq_took`、`DeltaSeqAll.seq_next`）。这是 `lg_took` 与 `lg_next` 的内容，对任意有限个请求证明，来自两个程序各自的步骤，没有作为前提。
2. 对执行域内的每条历史，HAProxy 到 nginx 一跳，以及转发与回传的归属，没有 SD 2.0 失步（`DeltaSeqWide.either_no_desync`）。响应可以在正文到齐之前写出，正文可以被丢弃，连接可以保持或关闭。
3. 有可达的历史：一个分块请求正在传输，之后它与第二个请求都在同一条连接上读完并得到响应；从同一状态出发，它也可以被放弃（`DeltaSeqWit.three_moments`、`DeltaSeqWit.and_given_up`）。

**两项最重要的限制：**

- 新的执行域是两种历史的**并集**。一条历史如果既有分块请求之后的连续请求，又有随到随转发的响应，或 HAProxy 对客户端请求的拒绝，就不在任何一边（IV-O457）。
- nginx 停在一个分块正文**中间**时，读到了哪个位置没有登记，也没有结论（IV-O455）。

客户端到 HAProxy 的请求方向仍不作结论。IV-XIII、IV-XIV-B、IV-XIV-D2-A 的定理与冻结的 SD 2.0 没有改动。仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="iv1063"></a>
## IV1063：`C_ch` 与原有生命周期的对应

| 状态 | D2-A 的 `C_ch` | `NgxLate` 系列 | 本阶段使用 |
| --- | --- | --- | --- |
| nginx 从哪里开始读 | 每次都从这个请求的开头判断 | 保持的连接，缓冲区中的位置 | 保持的连接，缓冲区中的位置 |
| 分块正文 | 有 | 没有：离开请求时要求 `by_length` | 有 |
| 提前响应与后台丢弃 | 没有 | 只有按长度的正文 | 两种正文都有 |
| 请求之后 | 没有步骤 | 有 | 有 |

`NgxLate` 系列只对定长正文证明，改动它会牵动约三万行。DELTA-III-C 的源站角色 `DMNginx.NgxChunk` 已经含有分块正文、提前响应、丢弃、拒绝正文、延迟关闭与保持连接，而且不提它的对端。所以 nginx 一侧直接使用这个角色，没有另写一份：`DeltaSeqNgx.sq_step` 的每一步都是它的一步（`DeltaSeqNgx.sq_body`）。

HAProxy 一侧使用 DELTA-I 的角色 `DMHaproxy.HapProxy`，在旁边加上分块请求的步骤（`DeltaSeqHap.hxstep`）：建立流，写头部，写正文，写最后一块。原有步骤没有修改。写最后一块之后，流的写方处于与定长请求相同的结束状态，所以 `h1s_destroy` 中是否保留连接的判断只有一份（`HapBack.keeps`）。

**没有采用“在静止点拼接两段执行”的做法。** HAProxy 可以在 nginx 还没有丢弃完上一个正文时就写出下一个请求，拼接会漏掉这种执行。

## IV1064、IV1065：完成之后的交接与下一请求的起点

| 结论 | 定理 |
| --- | --- |
| 任意多个请求之后，写到服务器连接上的字节是若干完整请求依次排列，再加最后一个请求的前段 | `DeltaSeqPut.seq_inv`、`DeltaSeqNow.text_now` |
| 当前流写的是最后一个，从前面各请求的末尾开始 | `DeltaSeqNow.cur_now` |
| 这一列字节对两个程序是同一列；nginx 用自己的状态逐个读取 | `DeltaSeqJoint.row`、`DeltaSeqJoint.took_row` |

正文还没到齐的定长请求，也只有内容没有确定，其余文本在建立流时已经确定（`DeltaSeqMsg.ready_now`、`DeltaSeqMsg.ready_more`）。

## IV1066–IV1068：响应的归属、提前响应与剩余正文

**HAProxy 读到的第 k 个响应就是 nginx 写出的第 k 个响应，HAProxy 把它当作哪个请求的响应，nginx 就是为哪个请求写的**（`DeltaSeqAns.answers`）。它对每个时刻成立，所以也包括正文还没到齐就写出、就被读到的响应。

- 双方看到的响应末尾相同，需要双方使用同一个方法。nginx 按它在请求开头读到的词回答，HAProxy 按流的方法读取。两者相同，因为字节相同（`DeltaSeqAns.word_meth`、`DeltaSeqHead.method_octets`）。`HEAD`、204、304 都在内（`DeltaSeqRead.one_text`）。
- nginx 拒绝正文时的 400 与 413 在模型中，之后连接关闭。
- 丢弃剩余正文与延迟关闭期间的读取在 `sq_step` 中，它们不改变第 1 条结论：下一个请求从被丢弃的正文的末尾开始。

## IV1069、IV1070：事实提取与 `lg_took`

`DeltaSeqTab.tab_s` 与 `way_s` 从状态得到表与正在转发的请求。`sound_s`：每个可达状态满足 `Sound_w`。`on_s`：每一步满足 `On_w`。由此得到 `Laid_g` 的全部条款，包括每个请求的 `lg_took` 与 `lg_next`（`DeltaSeqSafe.s_laid`）。`no_desync_g` 的另外三项前提是 `s_ask`、`s_rsp`、`s_stop`。其中 `s_rsp` 目前是**空条件**：没有登记响应的部分读取，所以它没有要检查的内容。

**已建模的行为提取没有遗漏**（`DeltaSeqAll`）。这只说明模型状态中的内容都有登记的行为，不说明执行模型覆盖了程序的全部行为；后者的缺口列在[未完成的覆盖义务](#left)中。每条从程序状态出发：

| 状态中的内容 | 定理 |
| --- | --- |
| 发往 nginx 的每个字节、两个方向响应的每个字节，都在某条已登记的消息中 | `seq_octet` |
| 正在转发的请求，状态是打开或截断，同一时刻只有一种 | `seq_under` |
| nginx 读完的每个请求 | `seq_took` |
| nginx 读到一部分的请求，**分块正文内部除外** | `seq_half` |
| HAProxy 读到的响应 | `seq_read` |
| 为客户端的哪个请求转发 | `seq_behalf` |
| 写给客户端的响应来自 nginx 的哪个响应 | `seq_passed` |

<a id="f37"></a>
## IV-F37：`Cut` 表示最终停止发送的位置

决定放弃与停止发送是两个时刻。现在 `Cut` 只在关闭或出错、不能再发送任何字节时登记；放弃之后、缓冲区还有字节时，仍登记为打开。

| 事项 | 定理 |
| --- | --- |
| 本阶段从一开始就按这种方式提取 | `DeltaSeqTab.dead_back`：从登记的时刻起，已生成与已写出的位置都不再变 |
| D2-A 的历史按这种方式重新提取，仍满足 `Laid_g`，仍没有失步 | `DeltaChunkCut.e_laid`、`DeltaChunkCut.exact_no_desync` |
| 一个请求只在一个位置截断 | `DeltaChunkCut.cut_once` |
| D2-A 原来较早登记的前缀，不长于最终发送的内容 | `DeltaChunkCut.early_cuts` |

D2-A 原来的提取是保守的：它把放弃之后每个中间位置都登记为截断。原定理保留，结论不受影响。

<a id="f38"></a>
## IV-F38：部分读取位置的来源

| 位置 | 来源 | 证据 |
| --- | --- | --- |
| D2-A 的 `CS_see` | **保守允许的中间进度。** 位置可以任意前进，不超过已到达的字节，没有与解析器的状态对应 | 安全结论对所有这样的位置成立 |
| 本阶段，nginx 不在分块正文中 | **解析器的实际位置**，即模型中的 `b->pos`（`PartRead.half`） | `DeltaSeqHalf.half_reading`：它在当前请求之内；`DeltaSeqAll.seq_half` |
| 本阶段，nginx 在分块正文中 | **没有登记** | 没有，见 IV-O455 |

所以第三类没有被假定为已解决。需要证明的是：分块解析器停下的位置在 HAProxy 已写出的同一个请求之内。读完时的位置不依赖这一项，`seq_took` 已经覆盖。

<a id="iv1071"></a>
## IV1071：见证

| 时刻 | 状态 |
| --- | --- |
| 中间状态 | 客户端没有写出末块。HAProxy 已生成 78 字节，已写出 76。nginx 的处理程序正在读正文，没有读完任何请求 |
| 后续一 | 第一个请求是 0–83，第二个请求按长度定界，是 83–118。同一条服务器连接，两个请求都由 nginx 读完，都得到响应并回传 |
| 后续二 | HAProxy 结束这个流，剩下的 2 个字节仍然发出，然后停止。登记为在 78 处截断，nginx 没有得到请求 |

三种情形都在执行域内，都没有失步。两个请求只用于说明执行域不空，一般定理对任意有限个请求。提前响应由一般定理覆盖，**没有单独的见证**。这是函数模型上的运行，没有向真实程序发送数据。

<a id="iv1072"></a>
## IV1072：执行域与安全结论

记 $\mathcal E_2$ 为 D2-A 的 `DeltaChunkSafe.Cwide`，$\mathcal S$ 为连续请求的 `DeltaSeqSafe.Swide`，$\mathcal E_3=\mathcal E_2\cup\mathcal S$ 为 `DeltaSeqWide.Either`。

| 要求 | 定理 |
| --- | --- |
| $\mathcal E_2\subseteq\mathcal E_3$ | `either_embeds`；IV-XIV-B 的域也在内：`either_wide` |
| 有可达的 $e\in\mathcal E_3\setminus\mathcal E_2$ | `DeltaSeqWit.three_moments`；`DeltaSeqWit.last_before` 说明 $\mathcal E_2$ 中分块请求之后不会再有别的状态 |
| 原有历史上，行为、消费与缺少来源的字节逐项等价 | `either_same` |
| 安全性独立判断 | `either_no_desync` |

`either_no_desync` 按两种情形分别使用 `chunk_no_desync` 与 `seq_no_desync`。**旧执行分支仍使用 D2-A 原有的行为 `C_deeds`**，其中截断按较早的时刻登记；精确截断的版本由 `DeltaChunkCut.exact_no_desync` 单独保证，不在 `either_no_desync` 中。

因为 $\mathcal E_3$ 是并集，前三项由构造即得，内容在第四项与 `DeltaSeqSafe.seq_no_desync`。

$\mathcal S$ 对每个状态的要求（`DeltaSeqJoint.In_dom`），以及留在 `sq_step` 之外的步骤：

| 条件 | 说明 |
| --- | --- |
| 转发的请求在请求模型之内 | 目标与 `Host` 符合 RFC 语法，长度字段在数值范围内（COV-41、COV-51） |
| 一条连接上的总字节数不超过 `off_t` 的范围 | 消息中还没到的部分也计算在内 |
| 响应正文的长度小于 $2^{63}$ | nginx 源站自己的规则：长度存放在有符号 64 位的 `off_t` 中（`NgxOrigin.counted`，见 DELTA-O13-D）。原来写的条件是不超过 HAProxy 能保存的 $2^{64}-1$，现在由这条规则推出（`DeltaSeqNgx.counted_len`） |
| nginx 不拒绝请求头部 | IV-O458 |

这些条件都不含消息边界、来源或安全性质。

结论沿用冻结的 SD 2.0，适用范围与来源前提同 [D2-A 报告](iv-xiv-d2.md#sd2)：HTTP/1.1，一条客户端连接，一条上游连接；响应的来源取自两个程序的生成步骤与流的归属，不由位置或读取顺序推断。

<a id="left"></a>
## 未完成的覆盖义务

| 编号 | 内容 | 归入 |
| --- | --- | --- |
| IV-O450 | 写出模型、`Sound_w`、`On_w`、`lg_took`、`lg_next` 对连续请求已证明。IV-O457 与 IV-O458 之外的执行仍没有覆盖 | 已在 [D2-B2](iv-xiv-d2b2.md#o450) 关闭 |
| IV-O452 | 分块请求之后的请求、它的响应与提前响应 | 已关闭，未覆盖的组合由 IV-O457 承接 |
| IV-O453 | 与 nginx 保持连接的生命周期接上 | 已关闭 |
| IV-O454 | 客户端写入的分块字节与 HAProxy 读出的内容，没有对照严格语法 | D2-B2，第二项 |
| IV-O455 | nginx 停在分块正文中间时的位置与已得到的内容 | D2-B2，第一项 |
| IV-O456 | HAProxy 分块写出的步骤没有 C 级证明，保留为 C 层可信对应义务 | G |
| IV-O457（新） | 同一条历史中，分块请求之后的连续请求，与随到随转发的响应或 HAProxy 对客户端请求的拒绝同时出现 | D2-B2，第三项 |
| IV-O458（新） | nginx 拒绝 HAProxy 写出的请求头部。它与 IV-O449 相关 | C |

IV-O454、IV-O455 与 IV-O457 没有在本阶段完成，由 [IV-XIV-D2-B2](iv-xiv-d2b2.md) 处理，现已关闭；其中 IV-O454 有条件关闭。`DeltaSeqSafe.s_part` 在那里放宽，本报告描述的是合入时的版本，差别见 [IV-F39](iv-xiv-d2b2.md#f39)。

HAProxy 与 nginx 的步骤由阅读源码得到，C 代码确实如此执行仍是可信前提。解析器标志位的前提（IV-O444）沿用。HTTP/1.0 的分块请求、`CONNECT`、`Upgrade`、absolute-form 仍在域外。

全部定理没有公理。

## IV-XIV-D2-A 的评审裁决（2026-12-30，PR 1027）

| 事项 | 裁决 |
| --- | --- |
| IV1062 | **A，限定于 D2-A 的实现对应目标** |
| IV-F34、F35、F36 | 通过 |
| IV-F37 | 登记截断的时刻，见[上](#f37) |
| IV-F38 | 部分读取位置的证据等级，见[上](#f38) |
| IV-O450 | 部分完成，保持开放 |
| IV-O451 | 暂缓 |
| 后续 | 批准 D2-B（IV1063–IV1072）；完成之前不进入 D2-C |

<a id="ruling"></a>
## IV-XIV-D2-B 的评审裁决（2026-12-30，PR 1048）

| 事项 | 裁决 |
| --- | --- |
| IV1072 | **A，限定当前执行域** |
| IV-F37 | 通过。精确截断的独立定理成立，旧提取继续保留 |
| IV-F38 | 通过。证据等级已经区分 |
| IV-O450 | 保持开放 |
| IV-O452、IV-O453 | 关闭；O452 未覆盖的组合由 IV-O457 承接 |
| IV-O454、IV-O455 | 优先推进 |
| IV-O456 | 保留为 C 层可信对应义务 |
| IV-O457、IV-O458 | 接受登记 |
| 后续 | 批准 IV-XIV-D2-B2，顺序为 IV-O455、IV-O454、IV-O457，然后重新验收 IV-O450 |
