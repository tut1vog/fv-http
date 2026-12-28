# SD-II-V 第一、二轮：HCC-X 冲突的独立安全意义

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**状态：待用户验收。** 按 PR #846 评审第六节，从“历史机制推出违反”转向反方向：HCC-X 的冲突能否在忠实观察下推出独立定义的通信错误。冻结的 HCC-X v0.1 一处未改（`check-sd-ii-v1.py` 核对冻结登记的散列）。新定理在 `theories/UErr.v`，第二轮的 V-C1 候选及其回归在 `theories/UClose.v`；全部登记在 `evidence/sd-ii-v/v1.json`。

## 一、独立的通信错误（V-I）

一个方向的真实情况 `UErr.gt`：写方实际生成的消息实例（`sent`：身份、事务、视图），以及读方每个读取位置实际是哪个实例的字节（`src`，`None` 表示不是任何生成的实例）。读方自己的记录（读取位置、归入的事务、解释出的视图）是它的执行事实。下列错误只用这些事实陈述，不引用任何 HCC-X 定义：

| 错误 | 定义 |
| --- | --- |
| `UErr.EMisattr` | 读方把一个生成的实例归入了它所属事务以外的事务（消息归属错误） |
| `UErr.EAlter` | 归入正确事务，但解释出的视图与生成的不同（内容被改变，视图按相等比较） |
| `UErr.EDup` | 同一个生成的实例在两个位置被读取（重复交付） |
| `UErr.ESourceless` | 一次读取不是任何生成的实例（无来源消息） |
| `UErr.EOrphanResp` | 服务器为一个它从未读取过请求的事务生成了响应 |
| `UErr.EUnopened` | 客户端为一个它从未发起的事务读取了响应（第二轮） |
| `UErr.ETwoFinals` | 服务器为同一事务实际生成了两个最终响应（第二轮，陈述的是生成的实例） |
| `UErr.EEarlyEnd` | 读方认定一条消息已结束，而写方实际从未结束它（第二轮） |

**忠实观察 `UErr.Faithful`**（把观察当作真实情况的证据所需的条件，都是关于记录与执行的独立陈述）：写方记录都是真实生成的实例；标为完整的写方列表列出全部生成的实例；读取的交付证据指向它实际读到的实例；生成的身份唯一。孤立响应另需 `UErr.FaithfulTook`：标为完整的请求读取列表列出服务器实际读取的全部事务；另一方向需 `UErr.FaithfulOpened`：标为完整的请求写出列表列出客户端实际发起的全部事务。EndConflict 需 `UErr.FaithfulEnds`：写方状态记录说 Ended 当且仅当它实际结束了该消息。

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
| Orphan（请求写出完整时读到未发起事务的响应，第二轮） | 推出 EUnopened；两个方向合起来 `UErr.orphan_err` | `UErr.orphan_take_err` |
| ExtraFinal（同一事务读到两个最终响应，第二轮） | 推出 EMisattr、EAlter、EDup、ESourceless 或 ETwoFinals 之一：要么某次读取本身是交付错误，要么服务器确实为该事务生成了两个最终响应。不需要比较视图：把非最终实例读成最终响应就是 EAlter | `UErr.take_cases`、`UErr.extrafinal_err` |
| EndConflict（读方见到写方没有结束的消息结尾，第二轮） | 推出 EEarlyEnd | `UErr.endconflict_err` |
| 关联冲突（两跳） | 推出代理执行中的错误配对（RT，PR #844，`RTGen.assoc_mispaired`；反方向 `RTGen.mispaired_assoc` 需要错误响应已写出） | 引用 |
| ConvR（响应转换） | **过强候选**：代理依法删除 `Proxy-Authentication-Info` 也判 ConvR（O-RT-1，见证待 RT-F08 修正） | 引用 |
| 两跳其余条款（ConvQ、Unrelayed、Dangling、DupRelay）、H1 边界类条款（Boundary、Overlap、CompConflict） | 未决（下一轮） | — |

`UErr.misattr_inst` 证明忠实性与冲突可以同时成立（非空）。忠实性不能省：`UErr.unfaithful_unwritten` 给出一条标为完整、却漏列读方实际读到的实例的写方记录，HCC-X 判 Unwritten，而真实情况中没有任何错误。IV #845 的第一种不准确观察就是这个形状，PH-29、PH-30 的严格写方记录（限制 U-III-5）也属于同类问题。

## 三、完成性限制（V-III，优先）

合法执行却无法判 Safe 的已知情况，以及下一版的候选修正方向。第二轮写了 V-C1 的候选模块与回归（见下一节），其余四项仍只是方向；都不改 v0.1：

| 编号 | 情况 | 证据 | 候选修正方向 | 回归要求 |
| --- | --- | --- | --- | --- |
| V-C1 | 响应完成、请求正文未读、连接关闭（RFC 9112 §9.3 允许）：当前 Gap，此后任何状态都不是 Safe（不是永久 Gap） | IV PR #845：`HccXRun.closed_never_safe`；`HccXLess.safe_reads` | 增加“合法放弃”的生命周期记录：已回答的请求在连接关闭后，未读部分可以记为放弃，而不要求完整读取 | IV 的关闭见证变为 Safe；PH-19 形状 `XOneH1Ex.h1b_early_inside` 仍判违反 |
| V-C2 | 有限记录已经确定的边界冲突判 Gap（U-I-D1） | `UHist1.early_gap`、`UHist1F.early_ext_all` | 写方列表未完成时，已经由同起点写出排除所有可能的情形判违反 | `UHist1.o_early` 变为违反；PH-04 形状的安全见证不变 |
| V-C3 | `OPTIONS //x` 没有目标身份，正确完整执行判 Gap（O-RT-2） | RT PR #847：`RTRightEx.two_slashes_gap` | 目标身份表示接受 RFC 9110 absolute-path 允许的路径 | 该执行变为 Safe |
| V-C4 | 响应转换沿用请求侧重建字段表（O-RT-1，另一方向：过强） | `RTConv.auth_info_dropped`（待 RT-F08） | 响应转换使用响应侧字段表 | 合法删除不判 ConvR；`UMech.m28` 等请求转换冲突不变 |
| V-C5 | 042：原始状态与参与者实际解释分离（过强候选） | `XFinal.h1rsp_low`、`XFinal.res408_earlier_final` | 按双方的有效解释判定 | HS 的 042 见证按有效解释重新判定 |

HS 转来的两条线索（较早响应为 101；非 408 的连接级拒绝）按 HS-F256、HS-F257 只算未覆盖类别。

### V-C1 候选：合法放弃的请求（第二轮）

`UClose` 是下一版的候选，只登记，不应用。它是 `XOneH1B.hobs` 上的新定义，v0.1 的文件一处未改：

- `UClose.Abandoned o k`：客户端最后写出的请求属于事务 k；服务器只读取了它的一部分，从未完整读取；服务器的状态记录说它放弃了这个请求（Aborted）；服务器为 k 写出了最终响应，客户端也读到了 k 的最终响应。
- `UClose.settle o`：去掉被放弃请求的部分读取和它的写出实例，响应记录原样保留。
- `UClose.HSafeA o`：`HWF o`，`o` 本身没有 v0.1 冲突，并且 `HComplete o`，或者存在被放弃的事务使 `HComplete (settle o)` 成立。

冲突仍然在原观察 `o` 上判定，不在 `settle o` 上判定，所以：

| 定理 | 结论 |
| --- | --- |
| `UClose.safe_safeA` | v0.1 的 Safe 都是候选 Safe（候选只增加 Safe 判定） |
| `UClose.viol_not_safeA` | v0.1 的任何 Viol 都不会变成候选 Safe |
| `UClose.early_inside_kept` | PH-19 形状 `XOneH1Ex.h1b_early_inside` 仍不是候选 Safe |
| `UClose.safeA_new` | 新增的候选 Safe 一定来自被放弃的事务 |
| `UClose.abandoned_server_answered` | 被放弃时：服务器有部分读取并记 Aborted，客户端读到了最终响应，服务器从未把该请求读成完整请求 |

回归（`UClose` 内，用 v0.1 自己的提前响应对照 `XOneH1Ex.early`：服务器只读了头部，作答后放弃）：

| 观察 | v0.1 | 候选 | 定理 |
| --- | --- | --- | --- |
| `XOneH1Ex.early 0 10`：部分读取从请求开头开始，服务器记 Aborted | Gap（`XOneH1Ex.h1b_early`） | **Safe** | `UClose.early_safeA` |
| `XOneH1Ex.early 5 10`：部分读取从请求中间开始（PH-19 形状） | Viol | 不是 Safe | `UClose.early_inside_kept` |
| 同一观察，服务器记 Going（连接未关，正文未放弃） | Gap | 不是 Safe | `UClose.early_going_kept` |
| 任何 v0.1 Viol | Viol | 不是 Safe | `UClose.viol_not_safeA` |

IV 执行上的回归（IV 的状态 g：HAProxy 到 nginx，nginx 在正文上关闭连接）写成了 `UCloseRun.v`，在 IV 的库已编译的环境中本地编译通过，4 条 `Print Assumptions` 闭合：

| 状态 | v0.1 | 候选 | 定理 |
| --- | --- | --- | --- |
| g：已回答，nginx 在正文上关闭连接 | Gap（`HccXRun.g_gap`） | **Safe** | `g_safeA` |
| a、d、e：已回答，正文未读，连接未关 | Gap | 不是 Safe（nginx 记 Going，不是放弃） | `open_kept` |
| a、d 列表标为完整；b 一侧带 Connection | Viol | 不是 Safe | `viol_kept` |
| b、f | Safe | Safe | `safe_kept` |

这个文件不能放进本仓库的任何库：IV 的分层检查 `check-iv-life.sh` 不允许生命周期库以外的文件加载 IVLife，也不允许库内的文件加载 SD-II 文件或 `HccXLess`、`HccXRun` 以外的 HCC-X 文件。所以它作为交接文件放在共享文件夹 `sd-ii-v/UCloseRun.v`，是否收入、如何收入由 IV 线决定；本 PR 不改 IV 的文件和检查。

所以 V-C1 的回归要求在 v0.1 自己的对照上已满足：提前响应后放弃的观察变为 Safe，PH-19 形状仍判违反，连接未关时的 Gap 不变。IV 执行上的那一条见上一段。候选的范围限制见 V-4、V-5。

## 四、限制

- **V-1** 可靠性定理目前覆盖单方向、Orphan 两个方向、ExtraFinal 与 EndConflict；H1 的边界、重叠与组件冲突，以及两跳的其余条款留到下一轮。
- **V-2** `EAlter` 用视图相等比较；HCC-X 的视图比较只比较双方都已知的分量，所以 Changed 推出的是“视图不同”，不是“有效语义不同”。
- **V-3** V-C2 到 V-C5 的候选修正只是方向，尚未写成候选模块，也没有回归。
- **V-4** V-C1 候选只放过“最后写出的请求”被放弃；客户端在其后还流水线写出了请求的情形不在候选内，仍判 Gap。服务器的关闭用它对该请求的 Aborted 记录表示，观察接口里没有服务器关闭连接的单独记录（`hclose` 是客户端一侧看到的关闭）。
- **V-5** V-C1 回归是具体观察上的证明；IV 的 `closed_never_safe` 是对关闭后所有状态的命题，候选是否对 IV 关闭后的所有状态都给出 Safe 尚未证明。ExtraFinal 推出的 ETwoFinals 是服务器一侧的错误，但它是否构成通信失步还取决于客户端如何处理第二个最终响应。

## 五、检查

`check-sd-ii-v1.py` 及其测试（已加入 `pr-check.py`；第二轮加了候选登记的检查：候选不改 v0.1、必须有回归、名字必须有定义）；`UErr`、`UClose` 本地编译，`Print Assumptions` 全部闭合。
