# IV-XIV-D2-B2：分块正文内部、客户端分块输入与统一的执行（IV1073–IV1084）

**结果（用户评审：A，2026-12-31；裁决见[文末](#ruling)）。** 按 [D2-B 的裁决](iv-xiv-d2b.md#ruling)依次处理 IV-O455、IV-O454、IV-O457，然后重新验收 IV-O450。在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上：

1. **nginx 停在分块正文中间时，位置与内容都有登记**（IV-O455）。它停在 HAProxy 写出的同一个请求之内，严格早于这个请求的末尾；它已取出的内容，是这个请求内容的前段（`DeltaSeqAll.seq_inside`）。
2. **客户端的分块输入与 HAProxy 的读取结果一致**（IV-O454）。对严格语法的任意有限个请求，HAProxy 记录的每个末尾就是客户端消息的末尾；读完的请求与客户端写出的请求，控制数据、内容与字段相同，trailer 是客户端写出的字段按 HAProxy 的规则整理后的结果；读到一半时，已取出的内容是前段（`DeltaClientRow.row_ends`、`DeltaClientRow.row_says`、`DeltaClientRow.row_part`）。这一项依赖一个关于 HAProxy trailer 解析器的可信前提（IV-O461）。
3. **连续请求、随到随转发的响应与 HAProxy 自己的拒绝，现在是同一个执行模型中的步骤**（IV-O457）。它们可以按程序步骤允许的任何次序，出现在同一条历史中。这个执行域内没有 SD 2.0 失步（`DeltaMixSafe.mix_no_desync`），D2-B 的连续请求域完整嵌入其中（`DeltaMixSafe.mix_embeds`）。旧观察全部保留，新增的只有分块正文内部的部分读取，见 [IV-F39](#f39)。
4. 有可达的历史：分块请求的响应传到一半，之后同一条连接上的第二个请求得到响应，再之后 HAProxy 拒绝客户端的后续字节（`DeltaMixWit.three_moments`）。

**三项最重要的限制：**

- 在统一的执行域中，**已写给客户端的字节都算已交付**。客户端只收到一部分、或连接丢失的情形，只在 D2-A 的历史中有（IV-O460）。因此总的执行域 `DeltaMixWide.Every` 仍是并集。
- 随到随转发的响应只有带 `Content-Length` 的一种。分块响应属于 D2-C，以关闭连接为末尾的响应也不在这里。
- 第 2 条比较的是客户端与 HAProxy，第 1 条比较的是 HAProxy 与 nginx。**两跳没有连成一条关于内容的定理**（IV-O459）。

SD 2.0 的失步结论仍不包括客户端到 HAProxy 的请求方向。IV-XIII、IV-XIV-B、D2-A 的定理与冻结的 SD 2.0 没有改动。D2-B 有一项定义放宽：`DeltaSeqSafe.s_part` 不再排除分块正文内部，影响见 [IV-F39](#f39)。仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="o455"></a>
## IV1073：分块正文内部的读取进度（IV-O455）

| 问题 | 定理 |
| --- | --- |
| nginx 的分块解码器在严格语法的正文末尾处，处于什么状态 | 已结束，或已拒绝（`DeltaSeqPlace.body_over`）。不要求数值范围：nginx 数不下的块大小会被拒绝 |
| 停在更早的位置时 | 位置在这个请求之内，已取出的内容是正文的前段（`DeltaSeqPlace.chunk_place`） |
| 头部末尾与分块的判断 | nginx 与语法一致（`DeltaSeqPlace.head_text`） |
| 在联合执行中 | `DeltaSeqAll.seq_inside`；读到的字节已登记为部分读取（`DeltaSeqAll.seq_half`） |

位置取自解析器的状态 `b->pos`，不是保守允许的进度。所以 [IV-F38](iv-xiv-d2b.md#f38) 表中的第三类现在也是**解析器的实际位置**。D2-B 的见证同时加强：中间时刻，nginx 停在位置 76，已取出块中的 5 个字节（`DeltaSeqWit.three_moments`）。

<a id="o454"></a>
## IV1074–IV1076：客户端的分块输入（IV-O454）

客户端写出严格语法的若干请求，每个按长度定界或分块，依次排列，后面可以跟任何字节（`DeltaClientRow.Row`）。字节如何分批到达不受限制。

| 结论 | 定理 |
| --- | --- |
| HAProxy 取出的块与严格语法的分块正文内容相同，trailer 从同一个字节开始。对 trailer 的读取没有假定 | `DeltaClientChunk.chunks_same` |
| 完成的请求：控制数据、内容、字段、末尾与 trailer | `DeltaClientChunk.any_ahead`、`DeltaClientRow.row_says` |
| 连续的多个请求，末尾依次相同 | `DeltaClientRow.row_ends` |
| 请求读到一半 | `DeltaClientRow.row_part` |
| 前提在具体执行中成立 | `DeltaClientWit.hello_row`、`DeltaClientWit.client_read` |

每个请求还有两个条件：方法不是 `CONNECT`，`Host` 恰好一个（`DeltaClientRow.Cmsg`）。边界相同是从 HAProxy 自己的执行得到的结论，不是前提。

这些定理对 HAProxy 的执行 `seq_run` 成立。统一执行域中每个状态的 HAProxy 部分都是这样的执行（`DeltaMixTab.low_seq`），所以它们在那里同样可用。

<a id="f40"></a>
**IV-F40：`TlrReads` 的证明强度。** `DeltaClientChunk.TlrReads` 要求：如果 HAProxy 的 trailer 阶段在一段字节上读完并得到若干字段，那么参考函数在同一段字节上、后面接**任意**字节时，也读完同一段，得到同样的字段。它是关于 HAProxy 函数的可信前提，没有证明，登记为 IV-O461，长期保留。见证所用的解析器满足它（`DeltaClientWit.cm_tlr`），这不说明 HAProxy 的 C 代码满足。

| 内容 | 证据 |
| --- | --- |
| 取出的块的内容与客户端正文相同；trailer 从同一个字节开始 | **独立证明**，不用 `TlrReads`（`DeltaClientChunk.chunks_same`） |
| trailer 在哪里结束、有哪些字段，因此也包括完成的分块请求的末尾、下一个请求的起点 | **依赖 `TlrReads`** |
| 头部的读法 | 依赖原有的可信前提 `HeadReads` |

另有两项限定：

- `row_part` 只对已读完头部的请求成立。HAProxy 仍在解析头部时（状态 `MHdr`），它不作结论。
- 这些定理的形式是“如果 HAProxy 读完了，读出的就是客户端写的”。**没有证明 HAProxy 必然接受每个严格合法的请求。**

<a id="o457"></a>
## IV1077–IV1080：统一的执行（IV-O457）

`DeltaMixHap.fxstep` 在 D2-B 的步骤 `DeltaSeqHap.hxstep` 旁边加上“正在传给客户端的最后一条响应”。原有步骤没有修改，也没有第二份。

| 步骤 | 内容 |
| --- | --- |
| `FBase` | D2-B 的任何步骤 |
| `FOpen`、`FMore` | nginx 响应的头部已到，HAProxy 写出头部；内容到多少，转发多少 |
| `FUnder` | 传输期间，程序的其他部分照常运行 |
| `FDone` | 到齐。它等于原来“整个读取、整个写出”的两步（`DeltaMixHap.finishes`） |
| `FStop`、`FAfter` | 客户端一侧先结束，响应停在这里 |
| `FRefuse`、`FOwn` | 前面的请求都已答复，HAProxy 的解析器拒绝后面的字节，用自己的响应回答，然后关闭 |

**归属来自程序状态，不是前提：** 正在传输的响应，就是 nginx 按次序的下一条，它为 HAProxy 当前的请求写出，长度等于 nginx 写出的长度（`DeltaMixJoint.mix_ngx`）。去掉最后这一条响应，剩下的就是 D2-B 的执行（`DeltaMixJoint.mix_seq`），所以 `lg_took`、`lg_next` 与请求方向的全部结论直接沿用。

| 结论 | 定理 |
| --- | --- |
| 每个可达状态的表满足 `Sound_w`，每一步满足 `On_w` | `DeltaMixTab.sound_m`、`DeltaMixTab.on_m` |
| `Laid_g` 的全部条款 | `DeltaMixSafe.m_laid` |
| 没有 SD 2.0 失步 | `DeltaMixSafe.mix_no_desync` |

**`s_rsp` 不再是空条件。** D2-B 报告中，响应的部分读取没有登记，这一前提没有要检查的内容。现在 HAProxy 正在转发的响应已登记为部分读取，`DeltaMixSafe.m_rsp` 证明它在 nginx 已写出的同一条响应之内。

## IV1082：行为提取没有遗漏

每条从程序状态出发（`DeltaMixAll`）。与 D2-B 相同，它只说明模型状态中的内容都有登记的行为，不说明执行模型覆盖了程序的全部行为。

| 状态中的内容 | 定理 |
| --- | --- |
| nginx 读完、读到一半的请求，以及分块正文内部的位置 | `mix_took`、`mix_half`、`mix_inside` |
| HAProxy 正在写的请求 | `mix_under` |
| 正在传输的响应：HAProxy 已用掉的字节、已写给客户端的字节、回答哪个请求 | `mix_going` |
| HAProxy 自己的响应：没有来源，回答 HAProxy 已有的一个请求 | `mix_own` |
| 三个方向上的每个字节 | `mix_octet` |
| 写给客户端的响应来自 nginx 的哪一条，传完的与传到一半的都包括 | `mix_passed` |

## IV1081：见证

| 时刻 | 状态 |
| --- | --- |
| 第一 | 客户端的第一个请求是分块的，nginx 已完整答复，共 67 字节。HAProxy 读到其中 64 个，已写给客户端 40 个：头部与内容的前两个字节 |
| 第二 | 第一条响应传完。同一条服务器连接上已发出第二个请求 |
| 第三 | 第二个请求也得到答复。客户端的后续字节在冒号前有空格，被 HAProxy 拒绝，它用自己的 400 回答，占客户端方向的 86–293 |

登记的行为与此逐项相符，没有失步。D2-B 的执行域没有“正在传输的响应”这种事实（`DeltaMixWit.new_here`），D2-A 的执行域中分块请求之后没有别的状态（`DeltaSeqWit.last_before`），所以这条历史在两者之外。响应中途被截断（`FStop`）由一般定理覆盖，**没有单独的见证**；见证由 [D2-C1](iv-xiv-d2c1.md#witness) 补齐。这是函数模型上的运行，没有向真实程序发送数据。

<a id="iv1083"></a>
## IV1083：扩大后的执行域

记 $\mathcal E_3$ 为 D2-B 的 `DeltaSeqWide.Either`，$\mathcal M$ 为 `DeltaMixSafe.Mwide`，$\mathcal E_4=\mathcal E_2\cup\mathcal M$ 为 `DeltaMixWide.Every`。

| 要求 | 定理 |
| --- | --- |
| $\mathcal E_3\subseteq\mathcal E_4$ | `every_embeds` |
| 有可达的 $e\in\mathcal E_4\setminus\mathcal E_3$ | `DeltaMixWit.three_moments`、`DeltaMixWit.new_here`、`DeltaSeqWit.last_before` |
| 原有历史上，行为、消费与缺少来源的字节逐项等价。**比较的是当前版本的提取**，不是 PR 1048 合入时的版本 | `every_same`；与合入时版本的关系见 [IV-F39](#f39) |
| 安全性独立判断 | `every_no_desync` |

与 D2-B 不同，连续请求一侧的嵌入不是由并集的构造得到的：每条旧历史对应新模型的一次执行，需要逐步证明（`mix_embeds`）。$\mathcal M$ 对每个状态的要求与 D2-B 相同（`DeltaSeqJoint.In_dom`），没有新增。这些条件都不含消息边界、来源或安全性质。

<a id="f39"></a>
## IV1084：旧执行域保持与旧观察保持（IV-F39）

这是两件不同的事：

- **旧执行域保持**：原来的每条历史仍在新的执行域中。`every_embeds` 证明了这一点，D2-B 的 `Swide` 与事实表 `S_facts` 的定义没有改动。
- **旧观察保持**：原来登记的行为仍然登记。D2-B 合入时的部分读取有一个条件：nginx 不在分块正文中。本阶段为 IV-O455 去掉了这个条件，所以**同一条历史登记的行为比原来多**。`every_same` 两边用的都是放宽之后的定义，它没有说明这一差别。

`DeltaSeqBefore` 写出合入时的观察 `B_deeds`、`B_took`、`B_unsent`，再与当前的比较：

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 原有的部分读取事实 | 全部保留 | `part_kept` |
| 新增的部分读取事实 | 恰好是 nginx 位于分块正文内部时的读取（`In_chunks`） | `part_split` |
| 行为 | 原有的，加上这些读取各自的“读到一部分” | `deeds_split` |
| `Took` | 原有的，加上位置之前的字节，归这个请求所有 | `took_split` |
| `Unsent` | 完全相同 | `unsent_same` |
| 按旧观察 | 仍没有失步 | `before_no_desync` |
| 统一的执行模型与旧观察 | 同样的差别，没有别的 | `mixed_split` |
| 新增的事实确实出现 | D2-B 的见证，中间时刻，字节 0–76 | `DeltaSeqWit.told_new` |

D2-A 一侧的提取 `C_deeds` 没有改动。

<a id="o450"></a>
## 重新验收 IV-O450

IV-O450 的原文是：“HAProxy 写出分块请求、nginx 读完分块请求之后的控制步骤没有模型。须对它们证明 `Sound_w`、`On_w`，特别是 `lg_took`。”

| 组成 | 状态 | 依据 |
| --- | --- | --- |
| HAProxy 写出分块请求的步骤 | 完成 | `DeltaChunkOut`、`DeltaSeqHap.hxstep` |
| nginx 读完之后：答复、丢弃、保持与关闭 | 完成 | `DeltaSeqNgx.sq_step` |
| nginx 在正文内部的位置 | 完成 | `DeltaSeqAll.seq_inside` |
| `Sound_w`、`On_w` | 完成，对统一的执行域 | `DeltaMixTab.sound_m`、`DeltaMixTab.on_m` |
| `lg_took`、`lg_next` | 完成，对任意有限个请求，来自两个程序各自的步骤 | `DeltaSeqAll.seq_took`、`DeltaMixAll.mix_took`、`DeltaMixSafe.m_laid` |
| 三种后续行为出现在同一条历史中 | 完成 | `DeltaMixSafe.mix_no_desync` |
| 步骤与 C 代码的对应 | **没有**，可信义务 | IV-O456 |
| nginx 拒绝请求头部 | **没有** | IV-O458 |

**IV-O450 已关闭**（用户裁决，2026-12-31）。它要求的模型与三项证明都已完成。剩下的两项各有独立编号，不随它关闭。

## 执行域之外的内容

| 编号 | 内容 | 归入 |
| --- | --- | --- |
| IV-O450、IV-O455、IV-O457 | 本阶段完成 | 已关闭 |
| IV-O454 | 客户端分块输入的对应 | 有条件关闭，可信前提由 IV-O461 承接 |
| IV-O456 | HAProxy 分块写出的步骤没有 C 级证明 | G |
| IV-O458 | nginx 拒绝 HAProxy 写出的请求头部 | C |
| IV-O459（新） | 客户端写出的请求与 nginx 读到的请求，没有一条跨两跳的内容定理 | 提高优先级 |
| IV-O460（新） | 统一的执行域中，写给客户端的字节都算已交付。客户端部分接收或丢失连接，与连续请求没有出现在同一个执行域中 | 由 [D2-C1](iv-xiv-d2c1.md) 处理，待评审 |
| IV-O461（新） | `TlrReads`：HAProxy 的 trailer 解析器与参考函数读法相同，是可信前提 | 长期保留，见 [IV-F40](#f40) |

以下条件沿用，仍是未完成的覆盖义务：响应方向的分块（D2-C），HTTP/1.0（D3），以关闭连接为末尾的响应与连续请求的组合，`CONNECT`、`Upgrade`、absolute-form，一条客户端连接与一条上游连接，连接上总字节数的上限。解析器标志位的前提（IV-O444）与拒绝的归属（IV-O449）没有变化。

HAProxy 与 nginx 的步骤由阅读源码得到，C 代码确实如此执行仍是可信前提。全部定理没有公理。

<a id="ruling"></a>
## IV-XIV-D2-B2 的评审裁决（2026-12-31，PR 1065）

| 事项 | 裁决 |
| --- | --- |
| IV1083 | **A** |
| IV-O450、IV-O455、IV-O457 | 关闭 |
| IV-O454 | 有条件关闭，`TlrReads` 由 IV-O461 承接 |
| IV-F39 | 整改：区分旧执行域保持与旧观察保持，见[上](#f39) |
| IV-F40 | 整改：写明 `TlrReads` 的证明强度，见[上](#f40) |
| IV-O456、IV-O458 | 保留 |
| IV-O459 | 提高优先级 |
| IV-O460 | 下一阶段优先 |
| IV-O461 | 接受登记，长期保留 |
| 后续 | 批准 IV-XIV-D2-C，先做 D2-C1（客户端实际接收与连接生命周期），再做 D2-C2（分块响应） |
