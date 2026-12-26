# SD-II-O 报告：组内单条响应的来源与 `Steady` 的审查（第二轮，第二部分，第一、二批）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

#696 的定向复审第四节提出：响应组的实例来源正确，不一定意味着组内每条响应的实例来源正确。第一批（第 0–6 节）回答这个问题的第一步，并按终审第五节审查 O-O2-3（去掉 `Steady`）。第二批（第 7–12 节）回应 #713 首轮评审：F113（加强候选共享见证、保留来源、绑定请求）、F114（组内记录序号与一一对应）、F115（撤回 PH-40 位置形式的说法），以及结合 HS #711 的 O-O2-3。源码是 `theories/SOResp.v`，登记是 `evidence/sd-ii-o/round2b.json`。全部定理在全局上下文下闭合（Print Assumptions）。

## 0. 结论

1. **`InstAttribV` 不区分组内的单条响应（SD353-C）。** HS 的宽松客户端交叉运行（`HSIdle.lax_crossing_run`，HS274）中，服务器唯一的响应组是连接自己的 408，它的内容恰好是一条 200 的文本（`HSIdle.r408b`）。宽松客户端丢弃 408 的头部，把内容里的 200 记在自己的请求 0 名下。这条记录的字节落在第 0 组的文本内部，第 0 组也正是第 0 条日志条目（Idled）的回答，所以 `InstAttribV` 在这一步的记录上成立（`lax_inst_v`；这一步的标签由 `lax_label` 给出）。客户端拿到的 200 是服务器从未决定的响应。
2. **按单条响应的候选 `InstAttribR`。** 要求每条记录的字节恰好是所在组中某一条响应的文本：`Piece m up ws w j r p t` 说第 $j$ 条响应 `r` 的文本是 `t`，前面是它之前各条临时响应的文本 `p`；记录的区间必须是 $[|v_0|+|p|,\ |v_0|+|p|+|t|)$。`lax_not_r`：在上述运行中它不成立，因为第 0 组只有一条最终响应（408），文本从组的起点开始，而记录从 408 的头部之后开始。
3. **`InstAttribR` 是 HF 的定理（O-O2-6）。** `inst_attrib_r`：在每条客户端仍在读取的带标签 HF 运行上，记在完整组名下的每条记录，都恰好是该组某一条响应的文本，位置就是它之前各条临时响应的文本之后。证明的三部分：记录不变式 `recs_p`（记录时客户端已消费前几组文本加本组已读临时响应的文本 `IText`，记下客户端自己的解析 `ClientSays`；之后组只在末尾增长，`vext_grows`、`vext_firstn`）；切分引理 `wrote_cut`、`piece_lift`、`wrote_piece`（借助共同的字节流，由 `HFMulti.rsp_text_unique` 把组文本在已读的临时响应处切开）；`HFDuplex.front_read`（客户端用宽松解析读出的文本就是服务器用严格格式写出的那一条）。`pipeline_r`：流水线的实际运行满足它。
4. **`InstAttribR` 比 `InstAttribV` 强。** 一条响应的文本总在组文本之内（`piece_within`）。`attrib_r_v`：`InstAttribR` 给出 `InstAttribV` 的组内包含（起点绑定 `GTexts`、两侧字节前缀、区间落在组文本内）。对照：流水线的两条记录满足它（`pipe_r`）；`SORead.swap_not_inst` 的交换不满足它（`swap_not_r`）。两条对照都在给定记录上检验。
5. **组内最后一条记录是最终响应（O-O1-5 的旧说法已撤回）。** 第一批把 `last_read_final` 称为 PH-40 在新记录上的位置形式；按 F115，这个说法撤回，见第 10 节。`last_read_final` 已按 F114 加强（第 9 节），它是关于最终响应的结论，不是 PH-40。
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
| O-O2-3 | P0 | SD353 | 部分完成（第二批，第 11 节）：`body_agrees_rv`；去掉 `Steady` 仍缺的事实见第 11 节 |
| O-O2-1 | P0 | SD353 | 以关闭结束的组与客户端读完后关闭的连接（未开始） |
| O-O1-2 | P0 | SD358 | PH-42 的忠实迁移：线路顺序、产生者编号、所记编号分开表示（未开始） |
| O-O1-5 | P0 | SD353 | 部分完成（第二批，第 10 节）：事实基础是 `SLHist.OneOverTwo`；组内情形 `rv_one_over_two`；跨组情形与 `SLHist.ph40_core` 的对应未证明 |
| O-O2-7 | P1 | SD353 | `EvAnswer`、带最终响应的 `EvEarly` 与 `vdone` 的计数对应（终审第三节） |
| O-O2-4 | P1 | SD355 | `R1_drop` 的显式事件（未开始） |

## 4. 五个问题

1. **改善了哪项安全定义？** 响应归属：从组级的 `InstAttribV` 细化为单条响应级的 `InstAttribR`，后者蕴含前者的组内包含（`attrib_r_v`），并且是 HF 的定理（`inst_attrib_r`）。建议以它替代 `InstAttribV` 作为主要归属候选（需评审）。
2. **哪种违反获得了新的独立安全意义？** 从另一条响应的内容中解析出的响应：组级来源正确，单条响应来源错误（`lax_inst_v`、`lax_not_r`）。它也是按值归属能看出、组级来源看不出的错配。
3. **哪些正常行为误判得到解决或被发现？** 发现组级候选会把这种错配判为正常（`lax_inst_v`）。`InstAttribR` 在每条 HF 运行上成立（`inst_attrib_r`），所以收紧到单条响应没有引入新的正常行为误判（在其范围内）。
4. **新增了哪些严格历史对应？** 没有。（第一批曾称 `last_read_final` 是 PH-40 的位置形式，已撤回，见第 10 节。）
5. **HS 获得了哪些可以直接使用的成果？** `Piece`、`InstAttribR`、`attrib_r_v`、`inst_attrib_r`；对 HS274 运行的来源判断（`lax_inst_v`、`lax_not_r`）；O-O2-3 的审查结论（第 2 节）。

## 5. 局限

- `inst_attrib_r` 的范围与 `SORead.inst_attrib_v` 相同：依赖 `STRun`（`Steady`）、`Framings`、客户端仍在读取，只覆盖已完整、以自身结束的组；以关闭结束的组与关闭后的客户端仍是 O-O2-1。`swap_not_r`、`lax_not_r` 在给定记录上检验。
- `lax_inst_v` 的记录是最后一步的标签，没有从整条带标签运行读出全部记录（这条运行不是 `Steady`，`SORead.STRun` 不覆盖它）。
- HF #709 修订了执行域，本批没有据此重新审查；交叉审查时要分开判断形式化执行中是否发生安全违反、执行是否在 RFC 限定域内。
- DCore v0.3 不冻结。

## 6. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD353-C 组内单条响应的字节来源 | 完成（`Steady`、仍在读取、完整组的范围内）：`InstAttribR`、`inst_attrib_r`、`pipeline_r`、`lax_not_r`、`swap_not_r`；第二批：`InstAttribRV`、`inst_attrib_rv` |
| SD353 O-O2-3 去掉 `Steady` | 部分完成：审查（第 2 节）；`body_agrees_rv`，缺口清单（第 11 节） |
| SD354 | 未开始 |
| SD356、SD358 | 未开始 |

---

# 第二批：#713 首轮评审的回应

全部新定理在 `theories/SOResp.v`，在全局上下文下闭合（Print Assumptions）。本批合入了 main 上的 HS #711（`HSIdle.Keeps`、`HSIdle.BodyAgrees`）。

## 7. 结论（第二批）

1. **F113：加强候选 `InstAttribRV`。** 对每个完整组 $i <$ `c_owner`，存在一组共享见证 `q v0 w ws h`：`q` 是客户端在位置 $i$ 登记的请求（`nth_error (c_sent k) i = Some q`；客户端实际写出的字节与它的对应需要另外的写出对应证明），组的文本 `w` 按 `q` 的方法和升级上下文写出（`Wrote (req_method q) (offers_upgrade q) ws w false h`），起点 `v0` 由前 $i$ 组绑定（`GTexts`），客户端与服务器两侧都以 `v0 ++ w` 开头；该组名下的记录数等于 `ws` 的长度；第 $n$ 条记录恰好是第 $n$ 条响应的文本（`Piece … ws w n r p t`，区间 $[|v_0|+|p|,\ |v_0|+|p|+|t|)$）；来源条件与 `InstAttribV` 相同（日志第 $i$ 条的回答 `Replied x ws w h'`，或请求的提前响应 `PreWell`），并且用的是同一个 `ws`、`w`。量词结构是“对每组，存在一组见证，对该组每条记录”，不是两个各自量化的性质的合取。
2. **`InstAttribRV` 蕴含完整的 `InstAttribV`（`rv_v`）和 `InstAttribR`（`rv_r`）。** `rv_v` 给出 `InstAttribV` 的全部内容，包括来源的两个分支；区间非空由 `piece_nonempty` 得到。
3. **`InstAttribRV` 是 HF 的定理（`inst_attrib_rv`），范围与 `SORead.inst_attrib_v` 相同。** 证明：由 `HFMulti.steady_xinv` 的 `GTexts` 与 `gtexts_in_nonempty` 得到组非空，由 `recs_at_count` 与 `HFMulti.GotInv` 得到记录数等于组长，所以第 0 条记录存在；在它上面用 `inst_piece` 取出见证；其余各条记录的见证由 `SORead.begins_unique_gtexts` 与 `HFDuplex.wrote_unique` 归一到同一组；来源的第一分支由 `HFMulti.group_interval` 得到并用 `wrote_unique` 归一，第二分支由 `SORead.inst_early` 得到。
4. **F114：组内记录序号与响应序号一致。** `recs_at i l` 是 `recs l` 中请求 $i$ 名下的记录，按记录顺序排列。`recs_got`：记录的请求编号与客户端的 `c_got` 一一对应；`recs_at_count`：$i$ 名下的记录数等于客户端在 $i$ 名下取得的响应数。`inst_piece`：第 $n$ 条记录是第 $n$ 条响应的文本。`piece_det`：每个位置只有一种分解；`piece_order`：位置靠前的响应文本在前；`rv_increasing`：在候选下，组内记录按位置严格前后排列。
5. **对照全部重新检验，并新增三条组内对照（第 8 节）。** 只有 `InstAttribRV` 同时拒绝重复记录和组内交换；`InstAttribR` 在两者上都成立。
6. **加强的 `last_read_final`（第 9 节）** 保留请求 `q`、记录位置 $n$、区间 $a$、$e$ 与服务器侧前缀。
7. **F115：撤回“`last_read_final` 是 PH-40 的位置形式”。** PH-40 的事实基础仍是 `SLHist.OneOverTwo`（一次读取覆盖两次写出）。`rv_one_over_two`：在加强候选下，一条记录不可能包含同组两条响应的文本（第 10 节）。严格历史对应的统计不变。
8. **O-O2-3（第 11 节）。** `body_agrees_rv`：在带标签运行上，`HSIdle.BodyAgrees` 可以替代 `Framings`；`Steady` 与 `reads` 仍保留。去掉 `Steady` 还缺四项事实，逐条列出。

## 8. 对照

| 对照 | 运行或记录 | `InstAttribR` | `InstAttribRV` | 依据 |
| --- | --- | --- | --- | --- |
| 流水线 | `HFMultiEx.two_done` 的带标签运行 | 成立 | 成立 | `pipeline_r`、`pipeline_rv` |
| 组间交换 | `SORead.l_swap` | 不成立 | 不成立 | `swap_not_r`、`swap_not_rv` |
| HS274 宽松读取 | `HSIdle.lax_crossing_run` 最后一步 | 不成立 | 不成立（`InstAttribV` 成立） | `lax_inst_v`、`lax_not_r`、`lax_not_rv` |
| 408 整条读取 | 同一服务器状态 `sm4 m`，客户端把整条 408 记在请求 0 名下（给定的客户端状态 `k408`） | 成立 | 成立 | `idle408_rv` |
| 重复记录 | `two_k` 上请求 0 名下记两次同一条响应 | 成立 | 不成立：记录数 2，组长 1 | `dup_r`、`dup_not_rv` |
| 组内交换 | `HFExpectConnEx.c8` 的组 `[r100; ok3_r]`，记录先 200 后 100 | 成立 | 不成立：位置 0 的记录不从组起点开始 | `eswap_r`、`eswap_not_rv` |
| 正常的临时响应 | 同一组，记录先 100 后 200 | 成立 | 成立 | `expect_rv` |

辅助引理：`gtexts_nil`、`piece_zero`（位置 0 的响应前面没有文本）、`e_piece0`、`e_piece1`、`e_rv_gen`、`ok3_wrote_e`。

说明：

- `idle408_rv` 的客户端状态是给定的，不是运行。HF 自己的空闲 408 运行（`HFMultiEx.idle_crosses`）结束时客户端已关闭（`MClosed`），不满足 `reads`，不在 `inst_attrib_rv` 的范围内；这属于 O-O2-1。
- 重复记录与组内交换是在给定记录上的对照，说明候选定义本身拒绝它们。在 HF 运行上，它们由记录的良构性排除：每条记录对应 `c_got` 的一项且顺序相同（`recs_got`），`c_got` 在一组名下的项数等于组长（`HFMulti.GotInv`）。所以这里要分开两件事：**候选自身的保证**是“组内第 $n$ 条记录是第 $n$ 条响应的文本、记录数等于组长、来源正确”；**HF 提供的记录良构性**是 `recs_got` 与 `GotInv`，`inst_attrib_rv` 用它们证明候选成立。
- “多条临时响应”的对照只构造了一条临时响应（100）加一条最终响应的组；有两条及以上临时响应的组由 `inst_attrib_rv` 一般地覆盖，没有单独构造运行。

## 9. 加强的 `last_read_final`（F114）

`rv_last_final` 只从候选出发：位置 $n$ 的记录 $(a, e)$ 对应请求 `q`、组 `ws`、第 $n$ 条响应 `r`（`nth_error ws n = Some r`），$a = |v_0|+|p|$，$e = |v_0|+|p|+|t|$，服务器侧以 `v0 ++ w` 开头；若 $n+1$ 等于该组记录数，`r` 是最终响应；若更小，`r` 是临时响应。`last_read_final` 是它在 HF 运行上的推论（经 `inst_attrib_rv`）。所用引理：`piece_index`、`piece_interim`、`piece_last`。

## 10. F115：PH-40 与一次读取覆盖两条响应

第一批第 0 节第 5 条把 `last_read_final` 称为 PH-40 的位置形式，这个说法撤回：PH-40 冻结为 `OneOverTwo(x_sw, x_cr)`，即一次读取覆盖两次写出；`last_read_final` 说的是组内最后一条记录是最终响应，二者不是同一事实。O-O1-5 的事实基础保持为 `SLHist.OneOverTwo`。

研究的问题：一次读取覆盖两条完整响应的文本，是否必然违反加强候选？

- **同一组内：是（第三批按 F116 加强了陈述，见第 13 节）。** `rv_one_over_two`：在 `InstAttribRV` 下，对组内任意两个位置 $j_0 < j_1$，记录区间不能同时包含两条响应的文本区间（`inside'` 与 `SLHist.inside` 同义）。证明用 `piece_inside_piece`：记录恰好是第 $n$ 条响应的文本，而组内响应的文本非空且按位置前后排列，所以包含在其中的响应文本只能是第 $n$ 条。
- **跨组：未证明。** 由 `rv_v`，记录落在本组文本之内；要说它碰不到后一组，还需要“后一组的文本从 $|v_0|+|w|$ 之后开始”这一 `GTexts` 前缀引理，本批没有写。
- **与 `SLHist.ph40_core` 的对应：未建立。** 需要把 `x_sw` 的写出区间对应到响应文本、`x_cr` 的读取区间对应到记录，本批没有做。所以不新增严格历史对应，统计不变。

## 11. O-O2-3：结合 HS #711

HS #711 把两项义务各自写成协议性质：客户端的 `HSIdle.Keeps`（HS303）与服务器的 `HSIdle.BodyAgrees`（HS304），并证明 `JRunK ∧ BodyAgrees ⇒ StrictAttrib`（`HSIdle.local_obligations_strict`），不用 `Steady`。

已证明：`body_agrees_rv`：`STRun ∧ BodyAgrees ∧ reads ⇒ InstAttribRV`。`BodyAgrees` 等价于 `Framings`（`HSIdle.framings_body_rule`），所以在带标签运行上服务器的义务只需 `BodyAgrees`。`Keeps` 在这里不需要，因为带标签运行已经是 `Steady` 的。

`JRunK ∧ BodyAgrees ⇒ InstAttribRV`（不带 `Steady`）没有证明。第二批列出四项缺口；按第二批复审（F117）重核后如下（第三批，第 13 节）：

| 事实 | 对应的证明步骤 | 重核后的判断 | 责任 |
| --- | --- | --- | --- |
| 1. 已消费字节的分解 | `HFMulti.steady_xinv` 给出已消费字节 = 前 `c_owner` 组的文本（`GTexts`）++ 本组已读临时响应（`IText`）；`HSIdle.jrun_minvc`（`MInvC`）只给出已消费部分之后剩下的（`AheadC` 或 `Crossing0`） | 当前证明路线仍缺 | SD-II 与 HS 协调 |
| 2. Idled 组的方法转换 | `Crossing0` 中的 408 按 Idled 条目的方法 `m` 写出，候选要求按登记请求的方法 | 已有专用引理 `HSIdle.idle_group_client`，已接入：`idle_wrote_body`、`crossing0_wrote_body`（第二批称“缺一条引理”有误，撤回） | SD-II |
| 3. 非 `Steady` 运行上的记录 | `SORead.STRun` 只给满足 $s\_done \le |c\_sent|$ 的步骤打标签 | 仍缺 | SD-II |
| 4. 已回答组的区间 | 来源第一分支用 `HFMulti.group_interval`，它需要 `Steady` | 需要去除 `Steady` 依赖 | SD-II 与 HS 协调 |

HS #714（待评审）说明在 HF 修正后的执行域上 `BodyAgrees` 不能普遍推出（`rfc_not_body`），所以它保留为显式前提，不写入正常 HTTP 执行域。

`reads` 保留：客户端关闭后（例如 `idle_crosses` 的结尾）不在范围内，属于 O-O2-1。本批没有整体复制 HS 的不变式。

## 12. 五个问题（第二批）与裁决

1. **改善了哪项安全定义？** 响应归属：`InstAttribRV` 把组文本、来源和组内每条记录绑定到同一组见证，并绑定到客户端在该位置登记的请求；它蕴含 `InstAttribV`（`rv_v`）和 `InstAttribR`（`rv_r`），并且是 HF 的定理（`inst_attrib_rv`）。
2. **哪种违反获得了新的独立安全意义？** 组内记录的重复与错序：每条记录单独看都是本组某条响应的文本（`dup_r`、`eswap_r`），但记录与响应不是一一对应、按序对应（`dup_not_rv`、`eswap_not_rv`）。
3. **哪些正常行为误判得到解决或被发现？** 流水线、先 100 后最终响应、整条读取的 408 都通过（`pipeline_rv`、`expect_rv`、`idle408_rv`）；`inst_attrib_rv` 说明在其范围内没有新的误判。未发现新的误判。
4. **新增了哪些严格历史对应？** 没有。PH-40 位置形式的说法已撤回（第 10 节）。
5. **HS 获得了哪些可以直接使用的成果？** `InstAttribRV`、`inst_attrib_rv`、`body_agrees_rv`；O-O2-3 仍需 HS 提供的事实清单（第 11 节）。

| 对象 | 裁决 |
| --- | --- |
| `InstAttribV` | 保留，作为组与来源的保证 |
| `InstAttribR` | 保留，作为逐条记录的形式 |
| `InstAttribRV` | 建议替代 `InstAttribV` 作为主要候选：它蕴含 `InstAttribV`，并在相同范围内是 HF 的定理（待评审决定） |
| DCore v0.3 | 不冻结 |
| 严格历史对应 | 无新增 |

### 待证明义务（第二批更新）

| 编号 | 优先级 | 状态 | 内容 |
| --- | --- | --- | --- |
| F113 | P0 | 完成 | `InstAttribRV`、`rv_v`、`rv_r`、`inst_attrib_rv` |
| F114 | P0 | 完成 | `recs_at`、`inst_piece`、`piece_det`、`piece_order`、计数；三条组内对照；加强的 `last_read_final` |
| F115 | P1 | 完成 | 撤回 PH-40 说法；`rv_one_over_two` |
| O-O2-3 | P0 | 部分完成 | `body_agrees_rv`；第 11 节的四项缺口 |
| O-O1-5 | P0 | 部分完成 | 组内 `rv_one_over_two`；跨组与 `ph40_core` 的对应未证明 |
| O-O2-1、O-O1-2 | P0 | 未开始 | 同第 3 节 |
| O-O2-7、O-O2-4 | P1 | 未开始 | 同第 3 节 |

### 局限（第二批）

- `inst_attrib_rv`、`body_agrees_rv` 的范围与 `inst_attrib_v` 相同：`Steady` 的带标签运行、客户端仍在读取、完整组。
- 重复记录、组内交换、`idle408_rv` 是给定记录或给定客户端状态上的对照。
- 跨组的 `OneOverTwo` 与 `ph40_core` 的对应未证明。
- SD356、SD358 与 HS291、HF #709 的交叉审查本批没有做。

---

# 第三批：第二批复审的整改（F116、F117）

复审裁决：`InstAttribRV` 作为 SD353 的主要响应归属候选，`InstAttribR`、`InstAttribV` 保留为弱性质及回归对照；不冻结为最终 R7。目前成立的协议定理的范围是 `STRun ∧ BodyAgrees ∧ reads ⇒ InstAttribRV`（`body_agrees_rv`；`inst_attrib_rv` 用 `Framings`），其中 `Steady` 仍在，且只约束完整组（$i <$ `c_owner`）。

## 13. F116、F117

**F116（P0）：`rv_one_over_two` 的结论不再允许空见证。** 第二批的陈述只给出 `q`、`ws` 与“`v0 ++ w` 是服务器输出的前缀”，调用者可以取 `v0 = w = []`：空文本上没有任何 `Piece`，后面的全称命题就真空成立。现在结论保留同一组见证 `q v0 w ws h r p t` 的全部绑定：

- `GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0`：组起点；
- `Wrote (req_method q) (offers_upgrade q) ws w false h`：组文本；
- `Begins (v0 ++ w) (c_all k)`、`Begins (v0 ++ w) (s_out s)`：两侧前缀；
- 当前第 $n$ 条记录的 `Piece … ws w n r p t`，以及 $a = |v_0|+|p|$、$e = |v_0|+|p|+|t|$；
- 在这同一组见证下，组内任意两个位置 $j_0<j_1$ 的响应文本不能都在记录区间内。

由 `Wrote` 与 `Piece` 的绑定，`w` 非空、第 $n$ 条响应的文本非空（`piece_nonempty`），全称命题不再真空。证明路线不变。

**F117（P1）：Idled 组的方法转换已接入。** `idle_wrote_body`：在 `BodyAgrees`、日志第 $i$ 条为 `Idled m`、客户端在 $i$ 登记了 `q`、组为单条 408 时，`Wrote m false ws w dd kk` 推出 `Wrote (req_method q) (offers_upgrade q) ws w dd kk`；它由 `HSIdle.idle_group_client` 与 `HSIdle.framings_body_rule` 得到，没有新前提。`crossing0_wrote_body`：对 `Crossing0 k s T`，在客户端随后登记了 `q` 的状态 `k'` 上（`Crossing0` 自身要求 $k$ 在该位置还没有登记请求，与 `HSIdle.crossing0_ahead` 的用法相同），组文本按 `q` 的方法写出。缺口表已按复审修改（第 11 节）。

措辞：第 7、12 节与入口文档中“客户端实际发出的请求”统一改为“客户端在该位置登记的请求”；客户端实际写出的字节与登记请求的对应需要另外的写出对应证明。

## 14. 五个问题（第三批）

1. **改善了哪项安全定义？** 没有新定义；`rv_one_over_two` 的结论现在与候选的见证绑定一致，可供 PH-40 的严格对应使用。
2. **哪种违反获得了新的独立安全意义？** 无新增。
3. **哪些正常行为误判得到解决或被发现？** 发现并修正了一个定理陈述的真空缺陷（F116）；不涉及正常行为的判定。
4. **新增了哪些严格历史对应？** 没有；历史覆盖统计不变。
5. **HS 获得了哪些可以直接使用的成果？** 加强的 `rv_one_over_two`；`idle_wrote_body`、`crossing0_wrote_body`；重核后的 O-O2-3 依赖表。

### 待证明义务（第三批更新）

| 编号 | 优先级 | 状态 | 内容 |
| --- | --- | --- | --- |
| F116 | P0 | 完成 | 加强 `rv_one_over_two` 的结论 |
| F117 | P1 | 完成 | `idle_wrote_body`、`crossing0_wrote_body`；依赖表重核；措辞统一 |
| O-O2-3 | P0 | 部分完成 | 缺口 1、3、4（第 11 节）；下一批：非 `Steady` 带标签运行与 HF 运行的对应，`JRunK ∧ BodyAgrees ∧ reads` 能否推出 RV |
| O-O2-1 | P0 | 未开始 | 客户端关闭后已完成的响应组 |
| O-O1-5 | P1 | 部分完成 | 跨组覆盖排除与 PH-40 对应 |
| — | P1 | 未开始 | 多条临时响应后接最终响应的正常对照 |
