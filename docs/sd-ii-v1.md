# SD-II-V 第一轮：HCC-X 冲突的独立安全意义

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**状态：待用户验收。** 按 PR #846 评审第六节，从“历史机制推出违反”转向反方向：HCC-X 的冲突能否在忠实观察下推出独立定义的通信错误。冻结的 HCC-X v0.1 一处未改（`check-sd-ii-v1.py` 核对冻结登记的散列）。新定理在 `theories/UErr.v`，登记在 `evidence/sd-ii-v/v1.json`。

## 一、独立的通信错误（V-I）

一个方向的真实情况 `UErr.gt`：写方实际生成的消息实例（`sent`：身份、事务、视图），以及读方每个读取位置实际是哪个实例的字节（`src`，`None` 表示不是任何生成的实例）。读方自己的记录（读取位置、归入的事务、解释出的视图）是它的执行事实。下列错误只用这些事实陈述，不引用任何 HCC-X 定义：

| 错误 | 定义 |
| --- | --- |
| `UErr.EMisattr` | 读方把一个生成的实例归入了它所属事务以外的事务（消息归属错误） |
| `UErr.EAlter` | 归入正确事务，但解释出的视图与生成的不同（内容被改变，视图按相等比较） |
| `UErr.EDup` | 同一个生成的实例在两个位置被读取（重复交付） |
| `UErr.ESourceless` | 一次读取不是任何生成的实例（无来源消息） |
| `UErr.EOrphanResp` | 服务器为一个它从未读取过请求的事务生成了响应 |

**忠实观察 `UErr.Faithful`**（把观察当作真实情况的证据所需的条件，都是关于记录与执行的独立陈述）：写方记录都是真实生成的实例；标为完整的写方列表列出全部生成的实例；读取的交付证据指向它实际读到的实例；生成的身份唯一。孤立响应另需 `UErr.FaithfulTook`：标为完整的请求读取列表列出服务器实际读取的全部事务。

## 二、逐条可靠性（V-II 第一部分）

| HCC-X 冲突条款 | 结论 | 定理 |
| --- | --- | --- |
| Misattr（错误归属） | 推出 EMisattr | `UErr.misattr_err` |
| Changed（内容被改） | 推出 EAlter（需要视图比较自反） | `UErr.changed_err` |
| Dup（重复交付） | 推出 EDup | `UErr.dup_err` |
| Unwritten（无写出来源） | 推出 ESourceless | `UErr.unwritten_err` |
| Unmatched（无匹配写出） | 推出 ESourceless、EMisattr 或 EAlter 之一 | `UErr.unmatched_err` |
| 单方向冲突整体 | 推出四种错误之一 | `UErr.dirconflict_err` |
| Orphan（请求读取完整时的孤立响应） | 推出 EOrphanResp | `UErr.orphan_resp_err` |
| 关联冲突（两跳） | 推出代理执行中的错误配对（RT，PR #844，`RTGen.assoc_mispaired`；反方向 `RTGen.mispaired_assoc` 需要错误响应已写出） | 引用 |
| ConvR（响应转换） | **过强候选**：代理依法删除 `Proxy-Authentication-Info` 也判 ConvR（O-RT-1，见证待 RT-F08 修正） | 引用 |
| ExtraFinal、EndConflict、两跳其余条款、H1 边界类条款 | 未决（下一轮） | — |

`UErr.misattr_inst` 证明忠实性与冲突可以同时成立（非空）。忠实性不能省：`UErr.unfaithful_unwritten` 给出一条标为完整、却漏列读方实际读到的实例的写方记录，HCC-X 判 Unwritten，而真实情况中没有任何错误。IV #845 的第一种不准确观察就是这个形状，PH-29、PH-30 的严格写方记录（限制 U-III-5）也属于同类问题。

## 三、完成性限制（V-III，优先）

合法执行却无法判 Safe 的已知情况，以及下一版的候选修正方向。本轮只写候选与需要翻转的见证，候选模块与回归在下一轮写，不改 v0.1：

| 编号 | 情况 | 证据 | 候选修正方向 | 回归要求 |
| --- | --- | --- | --- | --- |
| V-C1 | 响应完成、请求正文未读、连接关闭（RFC 9112 §9.3 允许）：当前 Gap，此后任何状态都不是 Safe（不是永久 Gap） | IV PR #845：`HccXRun.closed_never_safe`；`HccXLess.safe_reads` | 增加“合法放弃”的生命周期记录：已回答的请求在连接关闭后，未读部分可以记为放弃，而不要求完整读取 | IV 的关闭见证变为 Safe；PH-19 形状 `XOneH1Ex.h1b_early_inside` 仍判违反 |
| V-C2 | 有限记录已经确定的边界冲突判 Gap（U-I-D1） | `UHist1.early_gap`、`UHist1F.early_ext_all` | 写方列表未完成时，已经由同起点写出排除所有可能的情形判违反 | `UHist1.o_early` 变为违反；PH-04 形状的安全见证不变 |
| V-C3 | `OPTIONS //x` 没有目标身份，正确完整执行判 Gap（O-RT-2） | RT PR #847：`RTRightEx.two_slashes_gap` | 目标身份表示接受 RFC 9110 absolute-path 允许的路径 | 该执行变为 Safe |
| V-C4 | 响应转换沿用请求侧重建字段表（O-RT-1，另一方向：过强） | `RTConv.auth_info_dropped`（待 RT-F08） | 响应转换使用响应侧字段表 | 合法删除不判 ConvR；`UMech.m28` 等请求转换冲突不变 |
| V-C5 | 042：原始状态与参与者实际解释分离（过强候选） | `XFinal.h1rsp_low`、`XFinal.res408_earlier_final` | 按双方的有效解释判定 | HS 的 042 见证按有效解释重新判定 |

HS 转来的两条线索（较早响应为 101；非 408 的连接级拒绝）按 HS-F256、HS-F257 只算未覆盖类别。

## 四、限制

- **V-1** 本轮的可靠性定理针对单方向与孤立响应；ExtraFinal、EndConflict、H1 的边界、重叠与组件冲突，以及两跳的其余条款留到下一轮。
- **V-2** `EAlter` 用视图相等比较；HCC-X 的视图比较只比较双方都已知的分量，所以 Changed 推出的是“视图不同”，不是“有效语义不同”。
- **V-3** 完成性限制的候选修正只是方向，尚未写成候选模块，也没有回归。

## 五、检查

`check-sd-ii-v1.py` 及其测试（已加入 `pr-check.py`）；`UErr` 本地编译，9 条 `Print Assumptions` 闭合。
