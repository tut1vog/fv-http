# SD-II-O 报告：组内单条响应的来源与 `Steady` 的审查（第二轮，第二部分，第一批）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

#696 的定向复审第四节提出：响应组的实例来源正确，不一定意味着组内每条响应的实例来源正确。本批回答这个问题的第一步，并按终审第五节审查 O-O2-3（去掉 `Steady`）。源码是 `theories/SOResp.v`，登记是 `evidence/sd-ii-o/round2b.json`。全部定理在全局上下文下闭合（Print Assumptions）。

## 0. 结论

1. **`InstAttribV` 不区分组内的单条响应（SD353-C）。** HS 的宽松客户端交叉运行（`HSIdle.lax_crossing_run`，HS274）中，服务器唯一的响应组是连接自己的 408，它的内容恰好是一条 200 的文本（`HSIdle.r408b`）。宽松客户端丢弃 408 的头部，把内容里的 200 记在自己的请求 0 名下。这条记录的字节落在第 0 组的文本内部，第 0 组也正是第 0 条日志条目（Idled）的回答，所以 `InstAttribV` 在这一步的记录上成立（`lax_inst_v`；这一步的标签由 `lax_label` 给出）。客户端拿到的 200 是服务器从未决定的响应。
2. **按单条响应的候选 `InstAttribR`。** 要求每条记录的字节恰好是所在组中某一条响应的文本：`Piece m up ws w j r p t` 说第 $j$ 条响应 `r` 的文本是 `t`，前面是它之前各条临时响应的文本 `p`；记录的区间必须是 $[|v_0|+|p|,\ |v_0|+|p|+|t|)$。`lax_not_r`：在上述运行中它不成立，因为第 0 组只有一条最终响应（408），文本从组的起点开始，而记录从 408 的头部之后开始。
3. **`InstAttribR` 是 HF 的定理（O-O2-6）。** `inst_attrib_r`：在每条客户端仍在读取的带标签 HF 运行上，记在完整组名下的每条记录，都恰好是该组某一条响应的文本，位置就是它之前各条临时响应的文本之后。证明的三部分：记录不变式 `recs_p`（记录时客户端已消费前几组文本加本组已读临时响应的文本 `IText`，记下客户端自己的解析 `ClientSays`；之后组只在末尾增长，`vext_grows`、`vext_firstn`）；切分引理 `wrote_cut`、`piece_lift`、`wrote_piece`（借助共同的字节流，由 `HFMulti.rsp_text_unique` 把组文本在已读的临时响应处切开）；`HFDuplex.front_read`（客户端用宽松解析读出的文本就是服务器用严格格式写出的那一条）。`pipeline_r`：流水线的实际运行满足它。
4. **`InstAttribR` 比 `InstAttribV` 强。** 一条响应的文本总在组文本之内（`piece_within`）。`attrib_r_v`：`InstAttribR` 给出 `InstAttribV` 的组内包含（起点绑定 `GTexts`、两侧字节前缀、区间落在组文本内）。对照：流水线的两条记录满足它（`pipe_r`）；`SORead.swap_not_inst` 的交换不满足它（`swap_not_r`）。两条对照都在给定记录上检验。
5. **PH-40 在新记录上的位置形式（O-O1-5，部分）。** `inst_piece` 是带计数的 `inst_attrib_r`：记录的序号 $j$ 满足 $j+1 \le$ 客户端在该组下取得的响应数，且该数等于组的长度。由 `piece_last`、`piece_interim`、`piece_index`：`last_read_final` 说客户端在一组下的最后一条记录恰好是该组最终响应的文本，之前的每条记录都是临时响应。所以“临时响应被当作最终响应”（PH-40 的现象）在 HF 运行上按字节位置不会发生。这条结论还没有与 `SLHist.ph40_core` 的历史事实谓词建立对应，PH-40 的历史对应维持原状。
6. **O-O2-3 的审查结论：去掉 `Steady` 不只是换一个证明。** 见第 2 节。

## 1. 宽松客户端运行（SD353-C）

| 层次 | 运行中的事实 | 依据 |
| --- | --- | --- |
| 服务器决定的组 | 第 0 组 `[r408b]`，为 Idled 条目，文本 `head408 ++ smug_t` | `HSIdle.lax_crossing_run`、`lax_inst_v` |
| 客户端的记录 | 请求 0 名下的 `smug_r`（200），区间 $[|head408|,\ |head408|+|smug\_t|)$ | `lax_label`、`lax_inst_v` |
| `InstAttribV` | 成立：区间在第 0 组文本内，条目与组一致 | `lax_inst_v` |
| `InstAttribR` | 不成立：区间不是组内任何一条响应的文本 | `lax_not_r` |
| 按值的 `StrictAttrib`、`SimAttrib` | 不成立（HS 的结论） | `HSIdle.head_known_not_attrib` |

所以按来源的两个候选各自漏掉一种错配：`InstAttribV` 看不出“从另一条响应内部解析出的响应”，按值的归属看不出“值相同、实例交换”（`SORead.swap_not_inst`）。`InstAttribR` 两种都拒绝。

这条运行不是 `Steady` 的运行，客户端也不遵守 `Should`（`HSIdle.head_known_not_attrib`），所以它不在 `SORead.inst_attrib_v` 的范围内，不与任何已证明的 HF 保证矛盾。它说明的是候选定义本身：只要求组内包含的定义，不足以作为响应归属的安全定义。

本项目只在模型中写出这类见证；`r408b` 的内容由 HS 构造，用于说明定义的区分能力，不对应任何真实软件的复现。

## 2. O-O2-3：`Steady` 的移除（结合 HS #703）

`SORead.recs_ok` 及其后各定理用到三项只在 `Steady` 上证明的 HF 事实：

| 事实 | 在哪里证明 | 无 `Steady` 时 |
| --- | --- | --- |
| 客户端已消费的字节是前几组的文本加上本组已读的临时响应（`HFMulti.XInv`） | `HFMulti.steady_xinv` | HS #703 没有给出对应；`HSIdle.jrun_minvc` 给的是 `MInvC`，其中读取部分是 `AheadC` 或 `Crossing0` |
| `c_owner ≤ vdone`、`PreOk` | `HFMulti.steady_minv` | `HSIdle.jrun_minvc` 给出，但只对遵守 `Should` 的客户端 |
| 已回答组的字节区间（`HFMulti.group_interval`） | 需要 `Steady` | 无对应 |

`Crossing0` 正是 `Steady` 排除的情形：服务器在客户端还没有发送对应请求时就决定了一组（空闲 408），之后客户端的请求被记到这一组上（`HSAttrib.jrun_not_steady`）。这时 `InstAttribV` 的第一分支在定义上仍可能成立（条目、组、字节都对得上），但 `recs_ok` 的证明路线（`XInv`）不适用。

而客户端不遵守 `Should` 时，`jrun_minvc` 也不成立，第 1 节的运行说明这时组内包含会接受错误的响应。所以 O-O2-3 的结论是：

1. 对遵守 `Should` 的客户端，去掉 `Steady` 需要一条与 `XInv` 对应的、允许 `Crossing0` 的读取不变式，HS #703 还没有它；这是 SD-II 自己的证明任务，不能只复用 `jrun_minvc`（O-O2-3 维持 OPEN）。
2. 对不遵守 `Should` 的客户端，应该证明的是 `InstAttribR` 何时失败，而不是 `InstAttribV` 何时成立（O-O2-6）。

## 3. 待证明义务

| 编号 | 优先级 | 任务 | 内容 |
| --- | --- | --- | --- |
| O-O2-6 | P0 | SD353-C | 完成：`inst_attrib_r`。范围与 `SORead.inst_attrib_v` 相同：`STRun`、`Framings`、客户端仍在读取、记录的组已完整（$i <$ `c_owner`） |
| O-O2-3 | P0 | SD353 | 对遵守 `Should` 的客户端，允许 `Crossing0` 的读取不变式，去掉 `Steady`（第 2 节） |
| O-O2-1 | P0 | SD353 | 以关闭结束的组与客户端读完后关闭的连接（未开始） |
| O-O1-2 | P0 | SD358 | PH-42 的忠实迁移：线路顺序、产生者编号、所记编号分开表示（未开始） |
| O-O1-5 | P0 | SD353 | 部分完成：`last_read_final`（HF 运行上，组内最后一条记录是最终响应的文本）；与 `SLHist.ph40_core` 的历史谓词的对应未证明 |
| O-O2-7 | P1 | SD353 | `EvAnswer`、带最终响应的 `EvEarly` 与 `vdone` 的计数对应（终审第三节） |
| O-O2-4 | P1 | SD355 | `R1_drop` 的显式事件（未开始） |

## 4. 五个问题

1. **改善了哪项安全定义？** 响应归属：从组级的 `InstAttribV` 细化为单条响应级的 `InstAttribR`，后者蕴含前者的组内包含（`attrib_r_v`），并且是 HF 的定理（`inst_attrib_r`）。建议以它替代 `InstAttribV` 作为主要归属候选（需评审）。
2. **哪种违反获得了新的独立安全意义？** 从另一条响应的内容中解析出的响应：组级来源正确，单条响应来源错误（`lax_inst_v`、`lax_not_r`）。它也是按值归属能看出、组级来源看不出的错配。
3. **哪些正常行为误判得到解决或被发现？** 发现组级候选会把这种错配判为正常（`lax_inst_v`）。`InstAttribR` 在每条 HF 运行上成立（`inst_attrib_r`），所以收紧到单条响应没有引入新的正常行为误判（在其范围内）。
4. **新增了哪些严格历史对应？** 没有。`last_read_final` 是 PH-40 现象在新记录上的位置形式，与历史谓词的对应未建立。
5. **HS 获得了哪些可以直接使用的成果？** `Piece`、`InstAttribR`、`attrib_r_v`、`inst_attrib_r`；对 HS274 运行的来源判断（`lax_inst_v`、`lax_not_r`）；O-O2-3 的审查结论（第 2 节）。

## 5. 局限

- `inst_attrib_r` 的范围与 `SORead.inst_attrib_v` 相同：依赖 `STRun`（`Steady`）、`Framings`、客户端仍在读取，只覆盖已完整、以自身结束的组；以关闭结束的组与关闭后的客户端仍是 O-O2-1。`swap_not_r`、`lax_not_r` 在给定记录上检验。
- `lax_inst_v` 的记录是最后一步的标签，没有从整条带标签运行读出全部记录（这条运行不是 `Steady`，`SORead.STRun` 不覆盖它）。
- HF #709 修订了执行域，本批没有据此重新审查；交叉审查时要分开判断形式化执行中是否发生安全违反、执行是否在 RFC 限定域内。
- DCore v0.3 不冻结。

## 6. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD353-C 组内单条响应的字节来源 | 完成（`Steady`、仍在读取、完整组的范围内）：`InstAttribR`、`inst_attrib_r`、`pipeline_r`、`lax_not_r`、`swap_not_r` |
| SD353 O-O2-3 去掉 `Steady` | 部分完成：审查（第 2 节）；证明未做 |
| SD354 | 未开始 |
| SD356、SD358 | 未开始 |
