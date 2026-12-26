# SD-II-O 报告：去掉 `Steady` 后的响应归属（第三轮，O-O2-3）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

#713 的定向复审批准 `InstAttribRV` 作为 SD353 的主要响应归属候选，并要求本批集中解决 O-O2-3 剩下的三项义务。源码是 `theories/SONs.v`，登记是 `evidence/sd-ii-o/round3.json`。全部定理在全局上下文下闭合（Print Assumptions）。

## 0. 结论

**`Steady` 可以去掉，这是肯定结论。** 主要安全保证是 `local_obligations_rv`：对**每一条**带标签运行 `KTRun c d l (k, s)`（每一步客户端步骤都不丢弃无主输入，`HSIdle.Keeps`），只要服务器的分帧依据与客户端在同一位置登记的请求在 `no_body` 上一致（`HSIdle.BodyAgrees`），而且客户端仍在读取（`reads`），这条运行的记录 `l` 满足 `InstAttribRV`。不需要 `Steady`，也不需要任何合规等级。`inst_attrib_rvK` 是它用 `Framings` 的形式。

各定理的定位（F120）：

| 定理 | 定位 |
| --- | --- |
| `local_obligations_rv` | 主要安全保证：对所有带标签运行的记录成立 |
| `jrunk_rv` | 无标签执行的存在性推论：每条 `JRunK` 运行有一种带标签形式，其上成立 |
| `jrunk_kt` | 执行记录的存在性 |
| `kt_jrunk` | 带标签执行的真实性：每条 `KTRun` 都是 `HSIdle.JRunK` 运行 |

只引用 `jrunk_rv` 会让人误以为每个终态只需找到一种满足要求的记录解释；安全结论应以 `local_obligations_rv` 为准。

所以在没有 `Steady` 这一额外限制时，足以保证响应归属正确的是三条具体的通信保证：

1. **客户端不丢弃无主输入**（`HSIdle.Keeps`，HS303）：没有请求在等待时，客户端不会把非空白的输入丢掉而不记作响应。
2. **服务器与客户端对“响应能否带内容”的判断一致**（`HSIdle.BodyAgrees`，HS304）：在每个位置、每个状态码上，服务器分帧所依据的方法与客户端在该位置登记的请求方法给出相同的 `no_body`。按 HS #714，在 HF 修正后的执行域上这一条不能普遍推出，所以它在这里是显式前提，不写入正常 HTTP 执行域。
3. **客户端仍在读取**（`reads`）。

范围仍然只是完整的响应组（$i <$ `c_owner`）。

## 1. 三项义务的处理

| 义务 | 第二批的缺口 | 本批 | 依据 |
| --- | --- | --- | --- |
| 已消费字节的分解 | `HFMulti.steady_xinv` 只在 `Steady` 上 | 在 `JRunK` 上成立 | `jrunk_xinvn`、`jrunk_xinv`、`body_agrees_xinv` |
| 非 `Steady` 运行上的记录 | `SORead.STRun` 只给 `Steady` 的步骤打标签 | `KTRun`：`JRunK` 的带标签形式；记录不变式与计数照搬 | `KTRun`、`kt_jrunk`、`jrunk_kt`、`recs_gotK`、`recs_at_countK`、`recs_pK`、`inst_pieceK` |
| 已回答组的区间 | `HFMulti.group_interval` 需要 `Steady` | 不再需要它：组文本取自已消费字节，组来源取自服务器自己的写出记录 | `xinv_group`、`group_src`、`replies_gtexts_le` |
| Idled 组的方法转换 | 第二批已接入 | 本批的证明没有单独用到：组文本直接来自 `GTexts`，`group_client` 已覆盖 Idled 条目 | `HFMulti.group_client` |

### 1.1 已消费字节的分解（`jrunk_xinvn`）

`HFMulti.steady_xinv` 的客户端步骤需要 $s\_done \le |c\_sent|$，但读了这个界之后，只在登记新请求的那一步用到它推出的“组数不超过请求数”。两种步骤都只经由读取部分 `Ahead` 使用读取不变式 `HFMulti.MInv`。HS 的 `HSIdle.MInvC`（`HSIdle.jrund_minvc`，在没有漂移的运行上成立）有相同的各部分，只是把 `Ahead` 放宽成 `AheadC chain_laterX` 或 `Crossing0`。本批把两个步骤引理照搬到 `MInvC` 上（`sstep_vextC`、`read_caseC`、`server_xstepC`、`client_xstepC`；`aheadc_le` 是 `HFMulti.ahead_le` 的对应）：

- 读取步骤不可能处在 `Crossing0`：读取需要有请求在等待，而 `Crossing0` 要求该位置没有登记请求。
- 唯一可能处在 `Crossing0` 的客户端步骤，是丢弃无主的字节；在 `Keeps` 下被丢弃的输入是空白的，而组文本以状态行开头，所以被丢弃的是空串（`HSIdle.blank_wrote_nil`）。
- 登记新请求时，所在位置可能已经有一组（服务器在请求到来之前决定的 408）。为此不变式多加一条：该位置没有登记请求时，客户端在该组中什么也没消费（`XInvN`）。新请求登记后，这一组下的已读文本为空，读到的响应数也为 0（`HFClientConn.ki_owns`）。

### 1.2 组来源

`group_src`：对每个已决定的组 $i < s\_done$，服务器的写出记录（`HFServerConn.si_said`）给出它在 `s_out ++ s_left` 中的位置、前 $i$ 组的回答（`Replies`）和它所回答的日志条目（`Replied`）。`replies_gtexts_le` 是 `HFMulti.replies_gtexts` 去掉 $s\_done \le |c\_sent|$ 后的版本，只要求 $i \le |c\_sent|$。客户端已消费的字节是 `s_out` 的前缀（`HFConn.conn_ends`），所以两种分解在同一字节流上，起点与组文本由 `HFMulti.gtexts_unique`、`HFMulti.wrote_unique` 归一。提前响应的分支只用 `MInvC` 的 `PreOk` 和 `c_owner \le vdone`。

## 2. 这条结论能排除什么，不能排除什么

- **它覆盖 `Crossing0`。** 服务器在客户端请求到来之前决定的组（空闲 408），之后被客户端记在请求名下：只要客户端读完时仍在读取，`InstAttribRV` 就成立，来源是那条 Idled 条目。这与 SD357-B 的裁决一致：连接自己的 408 是允许的归属。
- **HS274：原证明用 `Steady` 排除它，新证明用 `Keeps` 排除它（F118 更正）。** HS274 的运行同时违反 `Steady` 和 `Keeps`（`HSIdle.head_known_not_attrib` 明确给出 `~ Steady`）。第二批的定理通过 `Steady` 把它排除在范围外；本批的定理不再要求 `Steady`，仍能通过客户端的 `Keeps` 义务把它排除：客户端丢弃 408 的头部而不记作响应，这一步违反 `Keeps`（`HSIdle.keeps_step`：在客户端真正能走的步骤上，`Keeps` 与“不漂移”等价）。所以旧证明依赖的全局限制，在这一例上可以由一条具体的客户端通信义务解释。`lax_not_rv` 说明这一步的单条记录 `l_lax` 违反加强候选；在去掉 `Keeps` 的完整带标签运行上的同一结论尚未给出。
- **没有 `BodyAgrees` 时没有保证。** 本批不证明 `InstAttribRV` 在缺少 `BodyAgrees` 时失败；已知的反例是按值的：`HSIdle.head_known_not_attrib`。
- **非 `Steady` 的运行确实存在**（`HSRefuse.done_can_pass_sent`、`HSAttrib.jrun_not_steady`），但本批没有构造“客户端仍在读取、并且读完了一个 Idled 组”的具体运行；HF 的空闲 408 运行（`HFMultiEx.idle_crosses`）读完后客户端关闭，不满足 `reads`。

## 3. 证明工具不足与性质不成立的区分

本批没有遇到性质不成立的情形：去掉 `Steady` 后结论仍成立，原来的依赖是证明路线的选择（`steady_xinv`、`group_interval`、`replies_gtexts` 里的界），不是候选性质本身的限制。仍然保留的两个前提，目前只有**充分性证明**（`local_obligations_rv`）和**相关反例**支持，它们对 `InstAttribRV` 的独立必要性尚未证明（F119 更正）：

| 前提 | 已有结果 | 实际说明的内容 | 对 RV 的必要性 |
| --- | --- | --- | --- |
| `Keeps` | `lax_not_rv` | HS274 那一步的单条记录 `l_lax` 违反 RV | 未证明：没有给出去掉 `Keeps` 后完整带标签运行上的 RV 违反 |
| `BodyAgrees` | HS #714 | 修正后的协议域不能普遍推出 `BodyAgrees` | 未证明 |
| `BodyAgrees` | HS291 | 缺少服务器义务时，已有的按值归属性质可能失败 | 未证明：需要另外建立与 RV 的对应 |

要说明 `BodyAgrees` 对本定理不可省，需要直接证明存在 `c d l k s` 使 `KTRun c d l (k, s) ∧ reads k ∧ ¬ InstAttribRV k s l`（第四轮 O-O3-3）。

## 4. 五个问题

1. **改善了哪项安全定义？** 定义不变；`InstAttribRV` 的协议保证从 `STRun ∧ BodyAgrees ∧ reads` 扩大到 `JRunK ∧ BodyAgrees ∧ reads`，不再依赖 `Steady`（`jrunk_rv`）。
2. **哪种违反获得了新的独立安全意义？** 只有条件性的解释（F121 更正）。`KTRun` 本身把 `Keeps` 写进了每一步，所以对 `local_obligations_rv` 取逆否只得到 `BodyAgrees ∧ reads ∧ ¬ RV ⇒ ¬ KTRun`；`¬ KTRun` 也可能意味着这份记录根本不对应合法运行。要得到“RV 违反必然伴随某一步 `Keeps` 违反”，需要先有一种不预设 `Keeps` 的合法带标签执行（例如在 `HFConn.JRun` 上打标签），再在其上证明这一点。这是第四轮 O-O3-2。
3. **哪些正常行为误判得到解决或被发现？** 连接自己的 408 先于请求决定（`Crossing0`）不再被排除在保证之外；它在保证范围内，并按 SD357-B 被判为正常。
4. **新增了哪些严格历史对应？** 没有；历史覆盖统计不变。
5. **HS 获得了哪些可以直接使用的成果？** `local_obligations_rv`（主要安全保证）、`jrunk_xinv`（`XInv` 在 `JRunK` 上成立）、`KTRun`、`jrunk_rv`（存在性推论）、`group_src`、`replies_gtexts_le`。

## 5. 待证明义务与局限

| 编号 | 优先级 | 状态 | 内容 |
| --- | --- | --- | --- |
| O-O2-3 | P0 | 完成 | `local_obligations_rv`：`KTRun ∧ BodyAgrees ∧ reads ⇒ InstAttribRV`，不用 `Steady`；`jrunk_rv` 为存在性推论 |
| O-O3-1 | P0 | 未开始 | 构造非 `Steady`、读完 Idled 组且客户端仍在读取的运行，或证明不可达 |
| O-O3-2 | P0 | 未开始 | 在不预设 `Keeps` 的合法带标签运行上，证明 RV 违反推出某一步 `Keeps` 违反（F121） |
| O-O3-3 | P0 | 未开始 | 判断 `BodyAgrees` 对 RV 的必要性，优先复用 HS291（F119） |
| O-O2-1 | P0 | 未开始 | 客户端关闭后已完成的响应组（去掉 `reads`） |
| O-O1-5 | P1 | 部分完成 | 跨组的覆盖排除与 PH-40 的严格对应 |
| O-O3-4 | P1 | 未开始 | 多条临时响应后接最终响应的正常对照 |

- 范围只包括完整的响应组；`reads` 仍是前提。
- `BodyAgrees` 是显式前提，不是正常 HTTP 执行域的事实。
- DCore v0.3 不冻结；不冻结为最终 R7。

## 6. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD353 O-O2-3 去掉 `Steady` | 完成：`local_obligations_rv` |
| SD353 O-O2-1 | 未开始 |
| SD356、SD358 | 未开始 |
