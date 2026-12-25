# SD-II-N 报告：消息来源、提前终止与响应归属（第三轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮研究的问题：如果一个 HTTP 组件还没读完就结束了当前观察，什么时候已经发生了安全违反，什么时候只是执行还没有结束？源码是 `theories/SNSource.v`，登记是 `evidence/sd-ii-n/source.json`，检查程序是 `scripts/check-sd-ii-n3.py`。全部定理在全局上下文下闭合（Print Assumptions）。第二轮见 [`sd-ii-n-v2.md`](sd-ii-n-v2.md)，它的验收结果登记在那份报告的第 11.8 节。

## 0. 结论

1. **良构记录上，`R1p` 的违反恰好是两类边界事实（SD341）。** 记录良构（`WFrec`）指：每一方从头开始一个字节接一个字节地读或写（`Contig`），没有空消息（`NonEmptyReads`），不读没有写出的字节（`Within`）。在这样的记录上：
   - `R1p` 不成立，则读的起点落在某个写的内部（`SLHist.StartInside`，PH-01），或者某个读跨过了某个写的起点（`Straddles`）（`r1p_boundary`）；
   - 两者都使 `R1p` 不成立（`boundary_r1p`；`Straddles` 一半是 `straddles_p`）；
   - `SLHist.OneOverTwo`（PH-40）是 `Straddles` 的特例（`over_straddles`）。

   `SMCore.r1p_violation` 的四类违反（多出的读、起点不在边界、读进下一个消息、非末次读提前结束）在良构记录上都归结为这两类。
2. **`R1p` 拒绝的其余记录，没有顺序读写的组件会产生。** 空读（`empty_spurious`）、跳过字节的读（`skip_spurious`）、读没有写出的字节（`unwritten_spurious`）、同一段字节读两次（`twice_spurious`）、同一段写两次（`dup_spurious`）都使 `R1p` 不成立，但都不是边界事实。它们是记录良构问题，不是 Desync。
3. **非空读取属于记录良构要求（SD342-A）。** HF 的读至少取一个字节（`SMCore.h1_nonempty`）；没有这个条件，第 1 点的刻画不成立（`empty_spurious`）。
4. **末次部分读取由读方自己的决定判断（SD342-B）。** HF 在读的时候就决定接下来是否继续读（`HFServerRead.ServerThen`）。`cl_of` 把这个决定变成 `R1t` 的标志，得到候选 `R1d`。
   - 继续读（`Next`）时，下一次读必然从写的内部开始，违反在这次读完成时就已确定（`next_partial`）；
   - 只看记录不能判断：`R1p` 成立，而它的两种延续一种是合法结束，一种是违反（`cut_open`）；
   - `SMCore.early_close` 的提前响应，在关闭发生之前截断：用“观察到关闭”作标志会拒绝它，用读方的决定（`Stop`）则接受它（`cut_close`）；
   - `R1p` 对每个截断都成立（`r1p_prefix`），所以它看不到 `cut_open` 中的违反。
5. **排出与拒绝必须计为读（SD354、SD352）。** 读方排出被拒绝消息的剩余部分时（`ST_drain`、`ST_passed`），如果只把实际使用的部分记为读，`R1p` 会拒绝正常执行（`drain_counted`）。被拒绝的消息如果不记为读，它的 400 响应就成了孤立响应（`refuse_counted`）。
6. **`R7p` 由服务器顺序与客户端最终性推出（SD343）。** 请求和响应两侧的 `R1p`、服务器按读的顺序回答（`H1Joint.ServerOrder`，RFC 9112 §9.3）以及客户端与服务器对最终响应的判断一致（`H1Joint.ClientFinal`），推出 `R7p`（`r7p_of_parts`）。所以在两侧 `R1p` 下，`R7p` 的违反就是这两者之一不成立（`r7p_parts`）。
   - 孤立响应：服务器违反了顺序（`orphan_order`），或者记录漏掉了一次读；
   - 未归属响应：截断不会产生，未交付和关闭都不是违反（`r7p_prefix`）；
   - 错误交付：客户端把临时响应当作最终响应时，第一个请求的最终响应交给了第二个请求（`interim_misread`）。按临时响应读，则没有问题（`interim_ok`）。
7. **历史对应保持。** PH-01、PH-09、PH-23、PH-40 由 `r1d_hist` 保持，PH-42 由 `SMCore.inversion_r7p` 保持。四项限定严格对应和一项条件性对应都没有退化。

## 1. 对照的执行定义（SD351）

| 本轮使用的 | 来源 | 用途 |
| --- | --- | --- |
| `HFServerRead.ServerThen`、`next` | HF-III-A | 读方在读时决定是否继续读 |
| `HFServerConn`：`W_shut`、`server_shut`、`server_replies` | HF-III-C | 服务器可以在任意两个字节之间关闭；停止后不再读；按日志顺序回答 |
| `H1Joint.jexec`、`ServerOrder`、`ClientFinal` | SD-II 联合执行 | 事件记录与响应归属 |
| `SMCore.R1p`、`R1t`、`R7p`、`early_close`、`h1_nonempty` | SD-II-M | 本轮审查的条款 |
| `SLHist.StartInside`、`TwoInOne`、`OneOverTwo`、`Inversion` | SD-II-L | 历史事实 |

HF 执行到事件记录的映射本轮没有证明，登记为待证明义务（第 6 节）。本轮所有结论都建立在事件记录上。

## 2. `R1p` 的来源保证（SD341）

| 违反 | 含义 | 良构记录上 |
| --- | --- | --- |
| 读比写多 | 消息来源不存在 | `StartInside` 或 `Straddles` |
| 起点不在写的起点 | 区间不一致 | `StartInside` 或 `Straddles` |
| 读进入下一个消息 | 来源不唯一 | `Straddles` |
| 非末次读提前结束 | 区间不一致 | `StartInside`（下一次读从写的内部开始） |
| 同一段字节读两次、写两次 | 重复提交 | 不可能（`twice_spurious`、`dup_spurious`） |

`r1p_boundary` 的证明找出第一个不对齐的读。它前面的读都与写相同；顺序读写使它的起点就是对应写的起点；于是它要么读过了写的终点（跨过下一个写的起点：`Straddles`），要么提前结束且不是末次读（下一次读从写的内部开始：`StartInside`）。

**哪些违反有 Desync 意义（SD341-C）：** 良构记录上的每个 `R1p` 违反都是一个边界事实：读方与写方对消息边界的划分不同。`StartInside` 有历史单元 PH-01；`Straddles` 中 `OneOverTwo` 的部分有历史单元 PH-40，其余部分（读跨过一个写的起点但没有包含整个写）是结构上的边界事实，本轮没有历史单元。记录不良构时的违反不计为 Desync。

## 3. 末次部分读取（SD342）

| 情况 | `R1p` | `R1t`（观察到关闭） | `R1d`（读方决定） |
| --- | --- | --- | --- |
| 提前响应后关闭，关闭已观察到 | 成立 | 成立 | 成立 |
| 同上，关闭尚未观察到（截断） | 成立 | **不成立**（误判） | 成立（`cut_close`） |
| 读方决定继续读，下一次读尚未发生 | 成立（漏判） | 不成立 | 不成立（`next_partial`） |
| 读方继续读，下一次读从写的内部开始 | 不成立 | 不成立 | 不成立 |

`cl_of`：`Stop` 与 `Switched` 不再读 HTTP/1.1 消息，取 `true`；`Next`、`Drain` 继续读；`Adrift` 可能继续读而没有任何字节被确定为消息起点，按继续读处理，取 `false`。

**回答本轮的问题：** 组件在读完之前结束观察时，如果它已经决定继续读，违反在那次读完成时就已发生，后续观察只是让它显现；如果它决定不再读，这是正常的提前结束；如果记录中没有它的决定，记录本身不能判断（`cut_open`）。`R1p` 把这种记录判为成立，`R1t` 用一个与协议无关的关闭标志判断，两者都不对。`R1d` 用 HF 读方在读时已作出的决定。

## 4. 响应归属（SD343）

| 违反 | 问题 | 回答 | 定理 |
| --- | --- | --- | --- |
| 孤立响应 | 是否必然意味着不存在合法请求来源？ | 在 `ServerOrder` 下不会出现；出现时是服务器违反顺序，或记录漏掉了一次读 | `orphan_order`、`refuse_counted` |
| 未归属响应 | 是否可能只是正常丢弃、关闭或未完成交付？ | 不会：响应一侧的截断保持 `R7p` | `r7p_prefix` |
| 错误交付 | 能否独立证明交给了错误的请求？ | 两侧 `R1p` 下，它来自 `ServerOrder` 或 `ClientFinal` 的失败；`ClientFinal` 的失败是客户端与服务器对最终响应的判断不同 | `r7p_parts`、`interim_misread` |

正常对照：临时响应 100 后接最终响应（`interim_ok`）；拒绝并回答 400（`refuse_counted`）；提前响应（`SMCore.early_legit`）。

## 5. 候选与历史回归

| 条款 | 本轮 |
| --- | --- |
| `R1p` | 良构记录上刻画为两类边界事实；对截断封闭，看不到已确定但未显现的违反 |
| `R1t` | 关闭标志没有协议对应，截断的提前响应被误判 |
| `R1d` | 候选：`R1t` 的标志取自读方决定 |
| `R7p` | 由 `ServerOrder` 与 `ClientFinal` 推出；对截断封闭 |
| `DCore02`、`DCore02t` | 不改，保留回归 |

| 单元 | 依据 | 等级 |
| --- | --- | --- |
| PH-01、PH-09、PH-23（请求）、PH-40（响应） | `r1d_hist` | 限定严格历史对应 |
| PH-42 | `SMCore.inversion_r7p` | 条件性严格历史对应 |

基线：研究范围 47，定义层覆盖 21/47，Kettle 子集 16/24，限定严格历史对应 4，条件性 1。本轮没有新增，也没有退化。

## 6. 待证明义务

| 编号 | 任务 | 内容 |
| --- | --- | --- |
| O-N3-1 | SD352 | HF 执行到事件记录的映射：读区间是读方消耗的字节，包括排出的字节 |
| O-N3-2 | SD352 | 被拒绝的消息也是一次读 |
| O-N3-3 | SD354 | 末次读的标志取自该次读的 `ServerThen`；客户端一侧（`HFClientRead`）同理 |
| O-N3-4 | SD357 | HF 服务器按日志顺序回答推出 `ServerOrder`；客户端对最终响应的判断推出 `ClientFinal` |
| O-SDIIO-1 | SD-II-O | 第二轮 `regen_unchecked`：后续线路承担重新生成字段的安全保证 |

HS-O44 涉及的协议语义修正继续由 HF 负责，本轮没有写协议义务。

## 7. 五个问题

1. **改善了哪项安全定义？** `R1t` 的关闭标志改为读方在读时作出的 HF 决定（`R1d`、`cl_of`）。`R1p` 在良构记录上刻画为两类边界事实。
2. **哪种违反获得了新的独立安全意义？** 良构记录上 `R1p` 的每个违反都是读写双方对消息边界的不同划分（`r1p_boundary`）。两侧 `R1p` 下 `R7p` 的违反是服务器顺序或客户端最终性的失败（`r7p_parts`）。
3. **哪些正常行为误判得到解决或被发现？** 截断的提前响应被 `R1t` 误判，`R1d` 接受（`cut_close`）。排出与拒绝如果不计为读会被误判（`drain_counted`、`refuse_counted`），这是对记录语义的要求。临时响应、未交付与关闭不被误判（`interim_ok`、`r7p_prefix`）。发现 `R1p` 漏判已确定但未显现的违反（`cut_open`、`next_partial`）。
4. **新增了哪些严格历史对应？** 没有。五项既有对应保持。
5. **HS 获得了哪些可以直接使用的成果？** `r7p_of_parts`：两侧 `R1p`、`ServerOrder`、`ClientFinal` 推出 `R7p`。`r1p_boundary`：良构记录上 `R1p` 等于没有两类边界事实，证明 `R1p` 只需排除这两类事实。

## 8. 局限

- 事件记录与 HF 执行的对应没有证明（第 6 节）。
- `Straddles` 中 `OneOverTwo` 之外的部分没有历史单元。
- 客户端一侧末次读的决定（`R1t` 的 `cc`）只说明了对称处理，没有单独的定理。
- SD353 没有复用 HS 的响应组区间；SD355 没有在 HF 执行中重建 `early_legit`。
- DCore v0.3 不冻结。

## 9. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD341-A `R1p` 四类违反的来源保证 | 完成：`r1p_boundary`、`boundary_r1p` |
| SD341-B 来源不存在、不唯一、区间不一致、重复提交 | 完成：第 2 节 |
| SD341-C 是否都有 Desync 意义 | 完成：良构记录上都是边界事实；不良构的不是 |
| SD342-A 非空读取 | 完成：记录良构要求（`empty_spurious`） |
| SD342-B 末次部分读取必须关闭 | 完成：`R1t` 误判截断，`R1d` 不误判（`cut_close`） |
| SD342-C 结合 HF 比较 `R1p` 与 `R1t` | 部分完成：`cl_of` 对应 `ServerThen`，HF 执行到记录的映射未证明 |
| SD343 响应归属 | 完成：第 4 节 |
| SD351 对照 HF、HS 的执行定义 | 完成：第 1 节 |
| SD352 请求来源区间与 HF 执行 | 部分完成：义务 O-N3-1、O-N3-2 |
| SD353 HS 响应组区间 | 未开始 |
| SD354 正常关闭、放弃和执行前缀 | 完成：`cut_open`、`cut_close`、`r1p_prefix`、`drain_counted`、`r7p_prefix` |
| SD355 重建 `early_legit` | 未开始 |
| SD357 HF 响应归属与 `R7p` | 部分完成：`r7p_of_parts`；义务 O-N3-4 |
