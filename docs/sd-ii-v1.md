# SD-II-V：HCC-X 冲突的独立安全意义（第一至四轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**状态：** 第一至四轮与 F261–F269 已随 PR #850 合入 main。第八、九节是下一轮（L3 其余五项复查与登记，PR #867），第十节是 F265、F266 与 F276–F279（PR #869），第十一节是 L1、L2 十四项复查与最终分层（F270–F275、F280–F283，冻结），待用户验收。

**原则（RT-III-A 评审第八节）：安全性与完整性分别维护，不通过放松冲突判定来解决完整性问题。** 本阶段的完成性候选都只改完整性条件，冲突一律仍由 v0.1 在原观察上判定（`UClose.viol_not_safeA`、`UClose.viol_not_safeU`）。
 按 PR #846 评审第六节，从“历史机制推出违反”转向反方向：HCC-X 的冲突能否在忠实观察下推出独立定义的通信错误。冻结的 HCC-X v0.1 一处未改（`check-sd-ii-v1.py` 核对冻结登记的散列）。新定理在 `theories/UErr.v`，第三轮的两跳条款在 `theories/UErr2.v`，第四轮的 H1 边界类条款在 `theories/UErr3.v`；候选：V-C1、V-C7 在 `theories/UClose.v`，V-C2、V-C6 在 `theories/UCand.v`，V-C8 在 `theories/UViewC.v`；全部登记在 `evidence/sd-ii-v/v1.json`。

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
| `UErr2.EDupRelay` | 代理把同一条上游响应实际做成了两条客户端响应（第三轮） |
| `UErr2.EUnasked` | 代理向源站写出了一个请求，它既不是任何客户端事务的转发，也不是代理自己发起的（第三轮） |
| `UErr3.EFrame`、`UErr3.EPartFrame` | 读方把不是任何生成消息的区间读成一条消息；部分读取的起点不是生成消息的起点，或越过了从那里开始的消息（第四轮） |
| `UErr3.ERetake` | 读方把同一段字节读了两次（第四轮，只用读方自己的事实） |
| `UErr2.EBadConv` | 代理实际转发了一个请求，写出的请求不是读到的请求按转发规则的转换（第三轮；规则是判定器的 `fwdq`、`fwdqx`，见 V-6） |

两跳的真实情况 `UErr2.ptruth`：代理实际做过的转发、读过的 A 侧请求、写过的 B 侧请求、自己发起的 B 事务、收到的上游响应实例和回传关系。`UErr2.Physical` 是代理的两条物理事实（转发是先在 A 读、再在 B 写；回传来自收到的实例），`UErr2.FaithfulP` 是两跳记录的忠实条件。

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
| ConvQ（请求转换，第三轮；F261 修正） | 推出 EBadConv：同一组见证里给出实际转发、代理对其来源的实际读取、以及为它生成的写出实例，比较用的就是这次读取和这个实例的视图（需要 `UErr2.Physical`）。`fwdq`、`fwdqx` 本身是否准确刻画允许的转换另行审查（V-6） | `UErr2.convq_err` |
| DupRelay（第三轮） | 推出 EDupRelay | `UErr2.duprelay_err` |
| 两跳 Orphan（第三轮） | 推出 EUnasked | `UErr2.orphan2_err` |
| Dangling、Unrelayed（第三轮） | **记录检查**：在物理代理的忠实观察上永远不成立。依据它们的 Viol 说明观察不忠实，不说明通信出错 | `UErr2.dangling_unfaithful`、`UErr2.unrelayed_unfaithful` |
| HopConf（单跳冲突） | 归到单跳结果 | 引用 `UErr.dirconflict_err` |
| Boundary（第四轮） | 推出 EFrame 或 EPartFrame（读方把不是任何生成消息的区间读成一条消息，或部分读取的起点与长度对不上生成的消息）；需要忠实分界 `UErr3.FaithfulFrame`，反例 `UErr3.unfaithful_boundary` 说明不能省 | `UErr3.boundary_err` |
| CompConflict（第四轮） | 组件的分界是该组件的真实分界（互斥、每条非空）时，推出相对该分界的 EFrame：读方对同一段字节的划分与该组件不同 | `UErr3.startinside_err`、`UErr3.twoinone_err`、`UErr3.compconflict_err` |
| Overlap（第四轮） | **读方自身的事实**：读方把同一段字节读了两次（ERetake），不需要写方的真实情况；与 v0.1 条款逐字相同 | `UErr3.overlap_reader` |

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
| V-C6 | O-RT-4（RT-III-A 正式提交）：代理完整接收的请求在下游流取消后合法结束，既不转发也不回答，完整性条件不接受 | RT PR #853：`RTAbortObs.unserved_gap`、`cancel_unsent_gap` | 请求侧的终止处置，对应已有的上游响应 `Abandoned` 处置；处置必须由真实的流重置或终止事件支持 | `cancel_unsent_gap` 在证据充分时判 Safe；负面对照：仅凭代理声明放弃，不能抹去已经发生的转发、处理或响应事实 |
| V-C7 | O-RT-5（RT-III-A 正式提交，优先于 O-RT-4，与 V-C1 联合审查）：请求已完整发出、源站从未读取、连接终止。写方无法知道读方是否消费，v0.1 却要求写方记 Aborted | RT PR #853：`RTAbortEx.gateway_cannot_say`、`closed_untaken_gap` | 由读方提供“未消费且不再读取”的终止记录，写方记录不变 | 只有写方证据时仍为 Gap；有读方完整证据时判 Safe；读方确实读过时拒绝该声明（见下文 V-C7 候选） |

### V-C8：连接级响应的分界比较（HS-854；用户已裁决为定义缺口，范围收窄，见下文 V-C8 候选）

HS 转来（PR #854，`docs/hs-vi-a-views-v1.md`，尚未经用户评审），本轮只登记，不改 v0.1，也没有写证明。

问题：`XOneH1B.hok` 对响应视图的分界分量 `h1bd`（`RResp5.bnd`：NoBody、Len、Chunked、ToClose）要求两侧已知时相等，`XOneH1B.hfull` 又要求响应视图的分界已知。服务器写连接级响应（`wk = None`）时没有对应的请求方法，只能按自己的字节给出分界；客户端把它归入待答请求，按方法与状态给出分界。HS 见证上两者相等，是因为那条 408 带 Content-Length，不是定义保证的。

初步判断：**定义缺口，不只是投影约定。**

- 分界在 v0.1 里是“读法”（NoBody、ToClose 等），不是“字节范围”。同一段字节可以有两个都正确的读法：例如服务器写出不带正文、随即关闭的 408，服务器一侧按字节是 ToClose，客户端若待答请求是 HEAD，则按方法是 NoBody。两侧取到的字节完全相同，`hok` 却判两者不一致，于是出现 Changed，也就是 Viol。按本阶段的原则，这是冲突判定过强，不是完整性问题。
- 投影约定救不了：要让服务器一侧给出与客户端相同的读法，服务器必须知道客户端会把它归入哪个请求、那个请求用什么方法，这正是服务器写连接级响应时没有的信息（与 O-RT-5 同类：不能要求一方根据自己得不到的信息改记录）。
- 两侧对字节范围的分歧已经由读取区间与写出区间的比较覆盖（`Boundary`，以及 `srcof` 要求读取区间等于写出区间）。所以对连接级实例，分界读法的比较是多余的，而且可能误报。

原提出的候选方向：连接级实例（`wk = None`）的视图比较不比较 `h1bd`，只靠区间比较确定分界；有事务的实例照旧比较。用户裁决把范围收窄到 `Res408` 的终止性 408。回归要求：HS 的 408 见证判定不变；构造一条读法不同、字节相同的连接级响应，v0.1 判 Viol，候选不判 Viol；分界真的不同（读取区间不等于写出区间）的观察仍判 Viol。是定义缺口还是投影约定问题，以用户裁决为准。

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

### V-C7 候选：完整发出而未消费的请求（第三轮，O-RT-5）

v0.1 对“写出但从未被读取”的请求，要求写方记 Aborted 或由连接自己的 408 解决。完整发出请求的写方无法知道读方是否消费了它（RT 的 `RTAbortEx.gateway_cannot_say`），所以给不出这条记录。读方可以给出：它的读取记录完整，没有读过该请求，并且不会再读。v0.1 没有位置放这条记录，因为读方状态列表只能列它读过的事务（`StWF (sq o) (rkeys …)`）。按 RT-III-B 的四分法，这属于“HCC-X 没有位置表达已有证据”。

候选在 `UClose` 中：`UClose.Unconsumed o u` 是读方的未消费声明 `u` 必须满足的条件（读方读取记录完整，且对 u 中的事务既无完整读取也无部分读取）；`UClose.HFinishedU` 在 v0.1 的完成条件上只多接受“k 在 u 中”这一种结束方式；`UClose.HSafeU u o` 仍要求 `o` 本身没有 v0.1 冲突。写方记录原样采用，不要求写方修改。

| 定理 | 结论 |
| --- | --- |
| `UClose.safeU_nil` | 没有读方声明时，候选与 v0.1 的 Safe 完全相同（情况一：只有代理侧证据，Gap 保持 Gap） |
| `UClose.viol_not_safeU` | 任何 Viol 都不会变成候选 Safe |
| `UClose.sent_unread_safeU` | 单跳 HTTP/1.1 上请求完整写出、从未被读、连接结束：v0.1 判 Gap；没有读方声明时候选也不判 Safe；有读方声明时判 Safe（情况二） |
| `UClose.read_not_unconsumed` | 读方确实读过该请求时，声明被拒绝，不能借声明判 Safe |

与 V-C1 的联合审查：两者都是读方的终止事实。V-C1 是读方读了一部分后放弃（`Abandoned`，部分读取加 Aborted），V-C7 是读方一点没读、不再读取（`Unconsumed`）。两个候选都只放宽完整性条件，冲突判定不动；IV 与 RT 的执行见证分别保留（IV 的在交接文件 `UCloseRun.v`，RT 的在 PR #853，尚未合入，本轮只按名字引用，没有在 RT 的执行上做回归）。两者是否合并成一个读方终止记录，留给下一版设计时与 RT-III-B 的部分消息观察一起决定。

### V-C2 候选：部分记录已经确定的边界冲突（第四轮）

`UCand.SameStartD`（判定 `UCand.HViolD`、`UCand.HSafeD`）：读取与某条已记录的写出同起点、不同终点，不要求写方列表完整。写出是顺序的，同一起点只能有这一条写出，所以：

| 定理 | 结论 |
| --- | --- |
| `UCand.samestart_ext` | 每个保留全部记录、补全写方列表的良构延伸都是 v0.1 Viol：新增的 Viol 都是被迫的 |
| `UCand.safe_not_samestart`、`UCand.safe_safeD` | v0.1 的 Safe 观察都没有这种情形，Safe 判定一个不少 |
| `UCand.viol_violD` | v0.1 的 Viol 都保留 |
| `UCand.early_violD` | `UHist1.o_early` 由 Gap 变为 Viol |

这个候选是增加冲突，不是放松冲突。

### V-C6 候选：代理完整接收后放弃的请求（第四轮，O-RT-4）

`UCand.AbandonedReq`：该事务在 A 跳的记录是 Aborted（任一侧），转发列表完整且没有它的转发，A 跳上也没有为它写出任何响应。`UCand.TCompleteR`（判定 `UCand.TSafeR`）在 v0.1 的“已转发或本地回答”之外接受这第三种结束方式，冲突不变。

| 定理 | 结论 |
| --- | --- |
| `UCand.tsafe_tsafeR` | v0.1 的 Safe 都保留 |
| `UCand.tviol_not_safeR` | Viol 不会变成 Safe |
| `UCand.abandonedR_control` | 负面对照：已经转发过、或已经为它写出响应的事务，不能用放弃这条路 |

RT 的见证 `cancel_unsent_gap` 在 PR #853，尚未合入，本轮没有在 RT 的执行上做回归（V-9）。

### V-C8 候选：连接级 408 按实际字节比较（第四轮，**放松冲突比较，按用户裁决 F256–F260**）

用户裁决：接受为 v0.1 的过强约束（定义缺口），批准候选修订，v0.1 继续冻结。连接级响应比较实际消息边界，不要求双方采用相同的定界方法；放松范围只限于满足 `Res408` 其他全部条件的终止性连接级 408，有对应请求的响应维持现有规则。候选完成证明与回归后，是否纳入 v0.2 由用户再决定。检查脚本要求放松冲突的候选带 `pending_ruling` 标记。

- **F256** `UViewC.hok_conn` 是去掉 `h1bd` 相等要求的 `hok`；`UViewC.Res408C` 只把 `Res408` 中的 `hok` 换成 `hok_conn`，其余条件（区间相同 `bsp y = bsp z`、408、关闭、最后一条、请求未读等）原样保留；`UViewC.HConflictC`、`UViewC.HCompleteC` 是 v0.1 的冲突与完整条件把 `Res408` 换成 `Res408C`；判定为 `UViewC.HSafeC`、`UViewC.HViolC`、`UViewC.HGapC`。`hok` 在别处一律不变。定界方法可以不同，但不能缺失：`hfull` 仍要求 `h1bd` 已知。
- **F257、F262** `UViewC.head_viol_safe`：一条良构观察，客户端写出的请求就是它解释响应所用的 HEAD 请求（`UViewC.qa_head`，满足 `UViewC.MethCons`），v0.1 判 Viol，候选判 Safe；`UViewC.head_only_bd`：两侧视图除 `h1bd` 外各分量一致，服务器记 `Len 0`，客户端按 HEAD 记 `NoBody`。**这是抽象构造的观察，不是 HF 执行。** 首版见证里客户端写出的是 GET、解释响应用的却是 HEAD，用户评审退回（F262），已改正。HS 已在 PR #859 造出同形的 HF 执行 `HSXHead.head_run`（尚未经用户评审），候选合入后由 HS 并列计算两版判定（F260、F268）。 HS 指出它现有的 200 后接 408 执行不能作见证（那条 408 带 Content-Length，两侧都是 `Len n`），并且 HS 视图函数 `rsp_hv_conn` 在无长度无分块时写死 `Len n`，不是执行事实。SD-II 已答复 HS：写方视图的 `h1bd` 只由写方自己的头部与关闭决定（`Len n`、`Chunked` 或 `ToClose`），不依赖方法；真正的差异只来自客户端依赖方法或状态的定界规则，例如待答请求为 HEAD、服务器写出 0 字节正文。HS 在 HS624–HS625 尝试从 HF 模型构造这样的执行。
- **F258** `UViewC.conflictC_conflict` 与 `UViewC.violC_viol`（候选冲突与候选 Viol 推出 v0.1 Viol）、`UViewC.safe_safeC`（v0.1 Safe 推出候选 Safe）；被消除的冲突：`UViewC.kept_unless_res`（除非某个事务被候选的 408 例外解决、而 v0.1 的例外不解决，否则冲突保留），`UViewC.res_only_bd`（这样的事务两侧 `h1bd` 都已知且不同，其余分量一致），所以被消除的冲突都落在批准的例外范围内。
- **F259** 回归：

| 场景 | 预期 | 定理 |
| --- | --- | --- |
| 仅连接级 408 定界方法不同，其他完整条件满足 | Safe | `UViewC.bd_only_safe` |
| 实际字节区间不同（HS274 形状） | Viol | `UViewC.interval_kept` |
| 关闭语义、正文、字段冲突 | Viol | `UViewC.content_kept` |
| 连接级 200 错误归属；未关闭的 408 错误归属 | Viol | `UViewC.misattr_kept` |
| 必要视图证据未知且无其他冲突 | Gap | `UViewC.unknown_gap` |
| 有对应请求的响应 | 与 v0.1 一致 | `UViewC.keyed_same` |
| 历史机制违反见证（PH-19 形状、内容被改） | Viol | `UViewC.witness_kept` |
| v0.1 的空闲 408 对照（带 Content-Length） | Safe | `UViewC.idle_kept` |

- **F260** 已请 HS 用同一条执行分别计算冻结版与候选版的判定；HS 主线仍以冻结版为准，候选结果并列报告。HS 的结果到达前，F257 只有抽象见证。

用户裁决中的设计原则也一并登记：HTTP 通信一致性应优先约束双方实际形成的消息边界、语义与事务归属；只有当解析决策差异具有独立的通信安全意义时，才要求决策本身一致。

所以 V-C1 的回归要求在 v0.1 自己的对照上已满足：提前响应后放弃的观察变为 Safe，PH-19 形状仍判违反，连接未关时的 Gap 不变。IV 执行上的那一条见上一段。候选的范围限制见 V-4、V-5。

## 四、限制

- **V-1** v0.1 的冲突条款都已归类：单方向五种、Orphan 两个方向、ExtraFinal、EndConflict、两跳的 ConvQ、DupRelay、Orphan、H1 的 Boundary、CompConflict 在忠实观察下推出独立错误；Dangling、Unrelayed 是记录检查；Overlap 是读方自身的事实；Assoc、HopConf 引用已有结果；ConvR 是过强候选（O-RT-1）。
- **V-2** `EAlter` 用视图相等比较；HCC-X 的视图比较只比较双方都已知的分量，所以 Changed 推出的是“视图不同”，不是“有效语义不同”。
- **V-3** V-C3、V-C4、V-C5 仍只是方向，没有写成候选：它们分别依赖 RT 的目标身份模块（`RTRightEx`）、RT 的响应转换模块（`RTConv`、`HFProxy.remade_resp`）和 HS 的 042 模块（`XFinal`），需要在那些模块之上写候选判定器。
- **V-4** V-C1 候选只放过“最后写出的请求”被放弃；客户端在其后还流水线写出了请求的情形不在候选内，仍判 Gap。服务器的关闭用它对该请求的 Aborted 记录表示，观察接口里没有服务器关闭连接的单独记录（`hclose` 是客户端一侧看到的关闭）。
- **V-5** V-C1 回归是具体观察上的证明；IV 的 `closed_never_safe` 是对关闭后所有状态的命题，候选是否对 IV 关闭后的所有状态都给出 Safe 尚未证明。ExtraFinal 推出的 ETwoFinals 是服务器一侧的错误，但它是否构成通信失步还取决于客户端如何处理第二个最终响应。

## 五、检查

`check-sd-ii-v1.py` 及其测试（已加入 `pr-check.py`；第二轮加了候选登记的检查：候选不改 v0.1、必须有回归、名字必须有定义）；`UErr`、`UErr2`、`UErr3`、`UClose`、`UCand`、`UViewC` 本地编译，`Print Assumptions` 全部闭合（第二轮 17 条，第三轮 12 条，第四轮 19 条，含 `UErr3`、`UCand`、`UViewC`）。

## 六、第三轮补充限制

- **V-6** EBadConv 用判定器的转换关系 `fwdq`、`fwdqx` 陈述。它的独立性取决于这两个关系是协议的转换规则，而不是冲突定义本身；V-C4（O-RT-1）说明响应方向的对应关系目前过强，请求方向的 `fwdq` 是否也有过强之处尚未审查。
- **V-7** V-C7 候选的读方声明“不再读取”是声明内容的一部分，观察接口里没有读方关闭连接的单独记录；候选只核对声明与读方读取记录不矛盾。回归只在单跳构造观察上证明，没有在 RT 的执行上做（RT 的见证尚未合入）。
- **V-10** HF-X-II 的 `cut_short` 见证（服务器生成 5 字节正文、只写出 3 字节就关闭，客户端按关闭定界合法地读成完整响应）提醒：生成的完整性、传输的完整性与接收方解析的完整性必须分开。本阶段的错误定义按这个区分写：`EAlter`、`EFrame` 比较的是生成的实例与读方的读取，不从读方解析成功推出写方完整写出；V-C1、V-C7 的终止记录也只陈述读方的事实。HF-X-III 将输出统一的生命周期事实接口（HFX30），判定仍由 SD-II 给出。
- **V-8** CompConflict 的结论相对组件的真实分界陈述；组件分界是否真实，由提供它的观察负责，本阶段不证明。
- **V-9** V-C6、V-C8 的回归只在 v0.1 自己的构造观察上做；RT（PR #853）与 HS（PR #854）的执行见证尚未合入，合入后再在它们的执行上做回归。

## 七、PR #850 评审整改（F261–F268）

- **F261**（P0）`UErr2.EBadConv` 原来的存在量词没有要求比较所用的读取是代理实际的读取，与 `convq_err` 结论里的读取记录是两个独立的存在量词。已改为同一组见证：转发 `(kA, kB)` 是实际转发、`kA` 是代理实际读取的事务、`x` 是代理在 A 跳对 `kA` 的读取、`y` 是它在 B 跳为 `kB` 生成的实例，比较用 `x`、`y` 的视图。
- **F262**（P0）`UViewC.o_head` 改为客户端写出的请求就是 HEAD（`UViewC.qa_head`），`UViewC.head_viol_safe` 与回归 `UViewC.bd_only_safe` 重做。
- **F263**（P1）登记：v0.1 的 `HWF` 不约束解释响应所用的方法与该事务请求的方法一致。候选谓词 `UViewC.MethCons`；`UViewC.head_meth` 证明首版见证（写 GET、读 HEAD）满足 `HWF` 却违反 `MethCons`，新见证满足 `MethCons`。是否把它加入 v0.2 的良构性由用户决定。
- **F264**（P0）PH-29、PH-30 的忠实性复查。`UMech.m30`、`UMech.m29_viol` 中 B 跳写方记录是严格文法对代理字节的划分，严格文法拒绝，记录为空且标为完整；可是代理确实生成了这条消息，所以这条记录不忠实，Dangling 也由此而来（`UErr2.dangling_unfaithful`）。那两条定理因此不能作为独立通信错误的证明。`UFaith` 在忠实观察上重建：B 跳写方记录是代理生成的那一条消息，区间是它写出的全部字节，视图是代理打算转发的请求（`UMech.req30`、`UFaith.req29`，这是登记为 supplied 的前提）；源站的读取记录是它自己的读取，区间相同（依据见下面 F269：由首次解析的剩余字节为空得出，不由流的 SWait 推出）。结论：

| 定理 | 结论 |
| --- | --- |
| `UFaith.f30`、`UFaith.f29` | B 跳良构、忠实（`UFaith.fhop_faithful`），v0.1 仅凭 Changed 判 Viol，并推出独立错误 EAlter：源站把代理的消息归入正确事务，却读成了另一个视图 |
| `UFaith.f30_two`、`UFaith.f29_two` | 带这一跳的两跳观察判 TViol，且没有 Dangling：违反不依赖记录检查 |

所以在忠实观察下，PH-29、PH-30 仍有独立的违反依据，但依赖两条 supplied 前提：代理生成实例的视图取它打算转发的请求；PH-29 中源站容错读取所取的字节就是代理写出的字节。按用户的指标，“抽象实例判 Viol 7/24”保持；“21/24 全部具有独立通信错误证明”仍未成立，PH-29、30 现在有了忠实观察上的证明，其余 L3 项尚未逐项复查。
- **F269**（P0，复审补证）原版由“流读出一条请求并进入 SWait”推出消费了全部字节，这一推理一般不成立：剩余字节不足以构成下一条消息时也是 SWait（`UFaith.swait_partial`：读出一条请求、剩下一个字节，流仍是 SWait）。已改为直接证明：
  - PH-30（`UFaith.x30_exact`）：源站对代理写出的 75 个字节首次解析即接受，剩余字节为空，所以读取区间恰为 [0, 75)。
  - PH-29（`UFaith.x29_exact`）：源站的读取器（`UMech.b_junk`）先把请求行 l（36 字节，到 CRLF 为止）与其余部分 t（32 字节）切开，且 x29 = l ++ t；保留 l 的前三个记号（19 字节）；再解析“改写后的请求行 ++ 同一个 t”。改写后的输入（51 字节）首次解析即接受，剩余为空，所以 t 全部被消费，改写后的请求行也全部被消费。至于原始请求行的 36 个字节算作已读，依据是读取器的切行步骤本身（`cut_line` 扫描到 CRLF）；这一点以及由此得到的区间 [0, 68)，依赖 UMech 提供的读取器模型，在此继续标为 supplied。
  - `Changed`、`EAlter` 两条定理不受影响；改动的是“双方实际消费相同字节区间”的证据：PH-30 已直接证明，PH-29 中转换后输入的消费已直接证明，原始输入与读取区间的对应仍是 supplied。
- **F265、F266**（P1）留到下一轮：Changed 区分视图差异与有通信意义的语义差异；Dangling、Unrelayed 迁到记录有效性检查的候选。
- **F267**（P1）已与 HF-X-III 对接：V-C1、V-C6、V-C7 需要的终止事实（已完整发出、已逻辑消费的范围、读方终止、流重置或事务终止、代理处置，以及“此后不会再发生”的单调性）请其在 HFX30 接口中给出，候选随后改为引用。RT 的 O-RT-4、O-RT-5 见证（`RTAbortObs.unserved_gap`、`RTAbortEx.cancel_unsent_gap`、`RTAbortEx.closed_untaken_gap`、`RTAbortEx.gateway_cannot_say`）已随 #853 合入，可在下一轮做执行级回归。
- **F268**（P1）已告知 HS F257 的 GET/HEAD 问题与候选定义；HS 的执行 `HSXHead.head_run` 在 PR #859，候选合入 main 后由 HS 并列计算两版判定，区分抽象过强与执行级过强。

## 八、L3 其余五项的忠实性复查（`UFaith2`）

每项回答用户的三个问题：判 Viol 所依据的观察是否忠实；去掉纯记录错误后是否仍判 Viol；能否推出不依赖 HCC-X 冲突定义的通信错误。

| 项 | 原观察的问题 | 忠实观察上的结论 | 独立错误 |
| --- | --- | --- | --- |
| PH-02 | 记录区间按重新序列化后的长度放置（`XTwoHF.placedq`），不是实际字节：写方 [0, 100)，读方 [0, 49)、[49, 76)。实际上前端转发 114 字节，后端先删 transfer-encoding 行再解析，取走 [0, 79) 和 [79, 107)（`UFaith2.x02_cut`：每次解析的剩余就是原始输入的后缀）。之后后端以 400 拒绝剩下的 7 字节，原观察仍把读记录标为完整 | 按实际区间重建，读记录标为不完整（被拒绝的消息在 v0.1 中没有登记位置，见 V-14）。第二次读取仍从唯一一条写出消息内部开始，HViol（`UFaith2.f02_viol`） | `UErr3.EFrame`：读方取走的区间不是写方实际生成的消息 |
| PH-21 | 同上：写方 [0, 76)，读方 [0, 29)、[29, 56)；实际 78 字节，读取 [0, 50)、[50, 78)，剩余为空（`UFaith2.x21_cut`）；PH-28 的源站同样恰好消费 65 字节（`UFaith2.x28_exact`） | HViol（`UFaith2.f21_viol`）；两跳 TViol 且没有 Dangling（`UFaith2.f21_two`） | `UErr3.EFrame` |
| PH-28 | 写方记录的视图是严格文法对代理字节的重新解析，不是代理打算转发的请求；区间按重新序列化放置（62 对实际 65），但两侧一致，不影响判定 | 按 F264 的约定（生成实例取代理打算转发的请求，字段名为 `x-host: evil`），B 跳本身就是 Changed，HViol（`UFaith2.f28`）。按重新解析的约定，B 跳无冲突，违反来自转换条款 ConvQ（`UFaith2.f28_reparse`，用实际 65 字节）。两种约定都判 Viol | `UErr.EAlter`（F264 约定）。语义变化有通信意义：客户端的字段名含冒号，不是合法的 field-name；源站却收到了一个客户端从未作为字段发送的 `x-host`，值为 `evil: 443` |
| PH-25 | 服务器记录为 External：目标由选择规则给出（supplied），其余分量取自 HF 客户端记录 | 以“流 1 承载客户端唯一的请求”为真相（`UFaith2.sgt`），记录忠实；仅凭 Changed 判 Viol | `UErr.EAlter`，且双方目标身份都已确定并且不同（`UFaith2.f25`） |
| PH-26 | 同 PH-25 | 同上（`UFaith2.f26`） | `UErr.EAlter`，`:authority` 为 a、服务器按 Host 取 b，目标身份不同。按 RFC 9113 §8.3.1 应以 `:authority` 为准，所以服务器服务的是客户端没有请求的权威方，这一差异有独立的通信意义 |

补充前提（supplied）：PH-02 前端原样转发字节（F250），后端读取时删去 transfer-encoding 行（`UMech.b_cl`）；PH-21 后端读取时删去 content-length 行（`UMech.b_nocl`）；PH-28 生成实例的视图（两种约定都已给出）；PH-25、PH-26 服务器的目标选择规则。

**结论。** 加上 F264、F269 的 PH-29、PH-30，L3 七项都已在忠实观察上重建：去掉记录错误后仍判 Viol，并且都推出不依赖 HCC-X 冲突定义的错误（PH-02、21 为 EFrame，PH-25、26、28、29、30 为 EAlter），都依赖上面列出的 supplied 前提。PH-02、PH-21 的旧证明所用坐标与实际字节不一致，这是本轮新发现的投影问题，与 V-14 同类：判定函数不变，换一种登记方式就会改变观察。本轮没有逐项复查 L1 的 13 项与 L2 的 1 项，所以“21/24 全部具有独立通信错误证明”仍为 OPEN。

## 九、本轮登记（只登记，不修改冻结版本，也不应用候选）

**限制与缺口。**
- **V-11** 观察记不住两个方向之间的事件顺序（HS PR #862 提出）。HConflict0、HComplete 只在同一方向内部比较区间，“服务器在读完请求之前答复”在观察里没有形状。提前响应本身合法，顺序证据的用处在归属，即响应写出时对应请求的读取进度。登记为 v0.2 接口候选，证据来源应是 HF-X 的联合事件历史。
- **V-12** 同键多行响应（100-continue、103）。HS 的 `NormalObs` 假设同键只有一行响应，适用域限于只有终局响应的交换。v0.2 方向交用户裁决：前若干行是 1xx，最后恰好一行终局响应，1xx 不在终局之后；同一跳两侧对 1xx 的边界与归属必须一致，语义内容不要求一致。
- **V-13** 一条连接上多条没有交换号的响应。维持现判：按 V-C8 裁决只放开终止性 408；其他连接级响应的例外须先有合法通信的执行见证，再交用户裁决。
- **V-14** 被拒绝并已答复的消息如何登记（REF 线 PR #866，用户已确认）。按“读到过一条请求、内容未知”登记，同一执行判 Gap（`RSEx.cut_head_apart`），列为永久回归案例。不推广到没有请求来源的连接级响应（用户的 RS-F02）。依赖旧抽取规则的结论：`XOneH13.h1obs` 不登记 Refused 项且把读记录标为完整，由它得到的 Viol（`RSEx.refused_viol`）只说明该抽取不忠实；`XOneH1Ex.h1b_of` 给 Refused 项写出的响应没有事务号，触发 Misattr（`RSEx.refused_bounds_viol`）。本节 PH-02 的复查也属于这一类：后端拒绝的尾部消息没有登记位置。

**提交给 SD-II 的需求（用户已正式转交，优先级 O-RT-5、O-RT-3、O-RT-4）。**
- **O-RT-5** 完整发送而永久未消费：`RTAbortEx.closed_untaken_gap`、`RTAbortEx.gateway_cannot_say`、`RTStages.never_taken`、`RTCut.untaken_needs_abort`。用户不接受通过修改写方记录消除这个 Gap（`untaken_if_aborted`）。HF-X 的执行事实为 `HFXStatus.Unconsumed`、`unconsumed_stays`，已被用户接受为 V-C7 的候选证据。
- **O-RT-3** 部分消息与永久截断：`RTCutEx.half_forgotten` 是反面对照（省略已开始的请求并标为完整可得 Safe），候选记录为 `RTCut.cuts`。与 IV 的提前关闭问题、V-14 联合处理。
- **O-RT-4** 请求侧放弃处置：`RTAbortObs.unserved_gap`、`RTAbortEx.cancel_unsent_gap`、`RTSettled.left_gap`。只为“放弃”设一个位置不够：代理已决定回 503 而回答没有写出时也缺去向（`RTOverEx.refused_unsent`）。V-C6 的执行事实改用 `HFXWhole.Forsaken`（完整接收、放弃、未转发、未回答并遵守放弃），`HFXStatus` 的 Idle 加 Left 不够（`HFXWholeEx.idle_left_early`）。
- **O-RT-2** 目标身份：RT 的 OPTIONS 见证之外，REF 的 HTTP/2、HTTP/3 封闭系统给出第二处独立来源（`RSH2.h2_wide_gap`、`RSH3.h3_wide_gap`）。
- V-C1 引用 `HFXStatus.GivenUp` 时须写明最终响应的归属（`gu_said` 中 `ri_group g = i`，这是服务器一侧的归属）。未提交的请求不能一律当作从未消费（`HFXStatusEx.read_then_left`）。

以上 RT、HF-X、REF 的名字来自各线尚未全部合入 main 的 PR，本 PR 只登记，不引用。

**后续版本的验收要求（用户已裁决）。**
- `RTOverEx.Keeps` 的五项（ke_lawful、ke_safe、ke_open、ke_wrong、ke_cut）登记为后续版本的必要回归检查，不是充分标准。
- 接受新的 Safe 判定时逐项回答：新增的终止事实由哪一方提供；能否从该方自身的执行历史推出；是否保留已经发生的写入、读取和归属事实；为什么这些事实足以解除原来的完整性义务。
- RT 的四条验收限制：不能通过省略已经发生的通信事实获得 Safe；不得要求一端声明只有另一端才能知道的事实；仍可能继续的部分消息不得被提前认定为永久终止；新增合法终止表达后，必须保持既有真实冲突的判定。

## 十、F265、F266（`UCand2`，只是候选，不应用）

### F265：把 Changed 分成语义差异与定界差异

`XOneH1B.hok` 比较十个分量。按用户裁决（F276），其中八个是通信语义（`UCand2.hsem`：角色、方法或状态码、目标、字段、内容、尾部字段、响应所答复的方法、是否关闭连接），两个是定界证据（`UCand2.hframe`：请求内容的起点、响应正文定界规则），`UCand2.hok_split`。关闭连接归入通信语义，因为它决定后续通信是否合法、连接能否复用以及未完成事务的生命周期；但关闭语义不同并不自动意味着已经发生有安全影响的通信错误：协议要求关闭、组件决定关闭、实际发生关闭、对端观察到关闭是四种不同事实，留待结合 HF-X 生命周期接口区分。据此：

- `ChangedSem`：双方视图在通信语义上不一致；`ChangedFrame`：通信语义一致，只在定界证据上不同。两者都蕴含 Changed（`UCand2.sem_changed`、`UCand2.frame_changed`）；反过来 Changed 必属其一（`UCand2.changed_split`，不用公理，所以写成双重否定）。
- 依赖 Changed 的 L3 见证都是语义差异：`UCand2.f30_sem`、`UCand2.f29_sem`、`UCand2.f28_sem`；PH-25、26 是目标身份不同（`UFaith2.f25`、`UFaith2.f26`）。
- `UCand2.frame_witness`（F277 收窄）：存在一跳，两侧记录覆盖相同字节，视图只差请求内容起点，v0.1 判 Viol，它是 ChangedFrame 而不是 ChangedSem。这只是一个抽象见证，不据此对定界差异作一般性结论。按 V-C8 的裁决，不提出全局修改 hok。

### F266：Dangling、Unrelayed 改为记录有效性检查（候选 V-C9）

`UCand2.TConflictV` 去掉 Unrelayed 与 Dangling，`UCand2.TWFV` 把“没有这两种情况”作为记录检查，判定为 `UCand2.TSafeV`、`UCand2.TViolV`、`UCand2.TGapV`。

| 定理 | 结论 |
| --- | --- |
| `UCand2.tsafe_iff`、`UCand2.tgap_iff` | Safe、Gap 完全不变 |
| `UCand2.tviolV_tviol`、`UCand2.tviol_V` | 候选的 Viol 就是记录通过两项检查的 v0.1 Viol |
| `UCand2.faithful_same` | 对物理代理的忠实观察，两版 Viol 一致（依据 `UErr2.dangling_unfaithful`、`UErr2.unrelayed_unfaithful`） |
| `UCand2.m30_changes`、`UCand2.m29_changes`、`UCand2.t77_changes` | 裁决改变的例子：v0.1 判 Viol，候选判记录无效。这三条都建立在 B 跳空写方记录与 Dangling 上 |
| `UCand2.f30_kept`、`UCand2.f29_kept`、`UCand2.f21_kept` | 忠实重建后的违反在候选下保持 |

用户已批准 V-C9 为 v0.2 候选（F278）；它仍是去掉冲突子句的放松，这一说明保留。它不把任何观察改成 Safe：改变的只是记录不忠实的观察，从 Viol 变为记录无效。

**记录无效的含义（F279）。** 记录无效表示该观察不能直接用于完整的安全裁决，不表示其中不存在真实通信错误。`UCand2.mixed_kept`：PH-30 的旧观察同时有 Dangling 和 B 跳冲突，候选判记录无效，它既不是 Safe 也不是 Gap，B 跳冲突仍作为诊断保留（`TConflictV` 成立）。

**v0.2 的三层结构（用户建议）。** 观察有效性（Invalid）、通信一致性（Viol）、证据完整性（Safe / Gap）。V-C9 属于第一层，V-C8 属于第二层的精化，V-C1、V-C6、V-C7 主要属于第三层。

## 十一、L1、L2 十四项的忠实性复核与最终分层（SD-II-V-6，F270–F275，`UFaith3`）

### F270：V-15 登记与排查

**V-15 原始字节坐标与规范化坐标混用**（用户裁决登记）。涉及实际边界的证明使用原始通信字节坐标；规范化坐标可用于抽象证明，但须写明适用范围；从规范化坐标推广到实际执行，须证明相关安全性质得到保持。已知受影响的是 L3 的 PH-02、PH-21（第八节，修正后判定不变）。

排查结论：L1、L2 的十四项都建立在区间关系谓词上（`SHist1`、`SHist2`、`SHist3`、`UHist1`、`UHist1F`、`UHist2`），谓词直接陈述写方消息区间与读方读取区间的相对位置，作用于任意观察，经 `XOneH1Hist` 搬到 HCC-X1。它们都不用重新序列化的长度放置记录，所以 **V-15 不影响这十四项**。历史材料没有给出完整字节流的单元，结论只依赖区间关系，不构造精确字节实例（符合用户的要求）。

### F271–F273：逐项复核

真相前提统一为 `UFaith3.ExactFrame`：写方记录完整，且其区间恰好是写方实际生成的消息。它比 `UErr3.FaithfulFrame` 更强，排除了虚构的写方区间（回应用户对 FaithfulFrame 的限制意见）；边界条款在此前提下给出定界错误（`UFaith3.boundary_exact`）。两个视图分歧单元另需请求方向的 `UErr.Faithful`。读取区间来自来源的读取事实。所有路线都只经过单跳的边界条款或视图分歧，**没有一项依赖 Dangling 或 Unrelayed**（F272），所以 V-C9 下判定不变。

| 单元 | 原证明 | 写方生成 | 读方消费 | 归属与完整性 | 独立错误（F273） |
| --- | --- | --- | --- | --- | --- |
| PH-01 | `HCCv1.ph01` | 前端按 Content-Length 划分并转发 | 后端按 chunked 读取，读取从写出消息内部开始 | 写方记录完整（谓词前提） | `UFaith3.ph01_err` |
| PH-05 | `SHist2.body_next` | 前端按 Content-Length 转发（F-058） | 后端忽略内容，把内容读作下一个请求的开头 | 同上 | `UFaith3.body_err` |
| PH-06 | `UHist1F.crosses_x` | 前端认为没有内容，写出两个请求 | 后端把第二个请求的开头当作第一个请求的内容（F-095），读取未完成也成立 | 同上 | `UFaith3.crossesX_err` |
| PH-08 | `SHist3.starts_inside` | 流式转发、不缓冲内容的前端（F-075） | 超时后剩余部分作为新请求读取（F-073） | 同上 | `UFaith3.starts_err` |
| PH-10 | `SHist2.field_split` | ALB 写出的第 j 个请求（F-088） | 后端第 j 次读取是同一请求，字段值不同 | 同一请求（来源），请求方向 Faithful | `UFaith3.field_err` |
| PH-19 | `SHist2.early_cut` | 代理降级写出的消息（F-017） | 后端提前结束，剩余作为另一请求的开头（F-018） | 写方记录完整 | `UFaith3.cut_err` |
| PH-20 | `UHist1.early_end` | 降级后前端插入 Content-Length（F-022） | 后端按 chunked 提前结束（F-023） | 同上 | `UFaith3.early_err` |
| PH-23 | `HCCv1.ph23` | 上游一个请求降级为一条消息 | 下游读成两个完整请求 | 同上 | `UFaith3.ph23_err` |
| PH-24 | `SHist1.ph24` | 降级写出的消息及其内容起点 | 同一读取的内容起点不同 | 同一请求，请求方向 Faithful | `UFaith3.role_err` |
| PH-32 | `UHist2.facts32_viol` | 浏览器的两条消息（F-271） | 服务器第二次读取从第一条消息内容的开头开始（F-070、F-273） | 写方记录完整 | `UFaith3.facts32_err` |
| PH-33 | `UHist1F.starts_inside_x` | 客户端完整发出的请求 | Varnish 超时后只读一半，后半作为新请求（F-073） | 同上 | `UFaith3.startsX_err` |
| PH-39 | `SHist3.ph39_next` | 后端的各条响应 | 前端为 HEAD 取得的响应记录越过该响应进入下一响应（F-033） | 响应方向写方记录完整 | `UFaith3.ph39_err` |
| PH-40 | `SHist3.cross_record` | 后端的 100 与后续响应 | 前端为该请求取得的响应从 100 开始，越过后续响应的起点（F-119、F-120） | 同上 | `UFaith3.record_err` |
| PH-03（L2） | `UHist1.other_end` | 缓存按最后一个 Content-Length 写出（F-145） | 服务器按第一个读取，起点相同、终点不同（F-146、F-147） | 写方记录完整 | `UFaith3.other_err` |

`UFaith3.EView` 把视图分歧的错误写成一个析取：误归属、视图被改变、重复交付、无来源，或定界错误（`UFaith3.split_err`）。

### F274：证据等级

`ExactFrame` 不是新的实现行为：它把原谓词已经要求的“写方记录完整”加强为“记录就是写方实际生成的消息划分”，所依据的是同一组描述写方发送内容的来源事实；对转发者而言是“转发者写出它所划分的各条消息”这一协议事实。因此其余十三项的证据来源没有因复核而改变。

**PH-40 改为 L2（用户裁决，F280、F282）。** `evidence/sd-ii-p/kettle24.json` 中 PH-40 的 Kettle 自身事实只有 F-100（SRC-K2025），登记为响应字段处理的缺口；严格证明依据的 F-119、F-120 来自 SRC-CRLF2026（`"kettle": false`），与 PH-03 依据 Watchfire 的情形相同。PH-40 的严格对应限于 **CRLF2026 的跨响应记录变体**，不据此宣称 Kettle F-100 的响应字段语义缺口已经解决，该缺口单独保留。调整只改变证据来源等级，不撤销 `UFaith3.record_err` 等证明。当前有效登记 `evidence/sd-ii-u/u2.json`、`u3.json` 已更新，`kettle24.json` 作为历史冻结记录不改。

### F275、F283：24 项最终分层（冻结）

| 层次 | 单元 | 数目 |
| --- | --- | --- |
| L1 Kettle 自身事实严格对应 | PH-01、05、06、08、10、19、20、23、24、32、33、39 | 12/24 |
| L2 独立历史证据补充对应 | PH-03（Watchfire）、PH-40（CRLF2026 跨响应记录变体） | 2/24 |
| L3 抽象机制实例（显式补充前提） | PH-02、21、25、26、28、29、30 | 7/24 |
| 现有机制事实未确立通信失步 | PH-11、12、27 | 3/24 |
| 未解决 | 无 | 0/24 |

累计：Kettle 自身事实严格对应 12/24；含独立历史证据 14/24；含抽象机制实例 21/24；在各自前提下具有独立通信错误证明 21/24；忠实观察下真实失步却判 Safe 的已知案例 0 项。全部 47 项的原有严格登记仍为 19/47，口径不同（含独立来源支持的严格实例）。

用户的四个问题：

1. **多少历史现象在忠实观察上能够严格推出 Viol？** 只用 Kettle 自身事实的 12 项；观察忠实性前提是 `ExactFrame`（两个视图分歧单元另加请求方向的 Faithful），读方消费依据历史读取事实。
2. **多少只能通过补充前提构造违反实例？** 共 9 项超出 Kettle 自身事实的严格对应范围：2 项依赖独立历史来源（PH-03、PH-40），7 项依赖研究者补充的抽象机制前提（L3）。
3. **多少能够进一步推出独立通信错误？** 全部 21 项。十四项 L1、L2 中，12 项为 EFrame 或 EPartFrame，2 项（PH-10、PH-24）为 `UFaith3.EView`；L3 七项为 EFrame 或 EAlter（`UFaith`、`UFaith2`）。
4. **是否存在明确的真实通信失步，在忠实观察下被 HCC-X 判为 Safe？** 在这 24 项中没有发现。

**冻结的局限（F283）。** `ExactFrame` 是写方真实性前提，读方消费的真实性仍依赖历史事实或执行语义；`EView` 是多种独立错误的析取，不能报告成已经确定发生了其中某一种；这些是具体实例或谓词层面的结论，不是机制的全称定理，也没有证明这些观察都由真实实现执行产生。

**阶段结论（用户确认的表述）。** 在所审查的 James Kettle 系列研究的 24 个历史现象单元中，HCC-X v0.1 对其中 21 项建立了违反证明及独立通信错误依据。其中 12 项基于 Kettle 自身历史事实，2 项基于其他历史研究提供的补充证据，7 项基于显式补充前提的抽象机制实例。其余 3 项的现有事实本身未确立通信失步。在本次审查中，尚未发现明确构成通信失步、具有忠实观察却被 HCC-X 判为 Safe 的案例。这不意味着 HCC-X 覆盖所有 HTTP 请求走私，也不是完整的跨版本安全可靠性定理。

Kettle 24 项的历史对应研究到此收尾。SD-II 下一阶段为 SD-II-VI（HCC-X v0.2 整合）。
