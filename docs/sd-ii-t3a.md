# SD-II-T-III-A：HTTP/1.1 字节区间接入 HCC-X1（HCC-X1 的 H1 实例），历史解释能力回归

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II-T-II 定向复审批准的 T41–T60 进行，叠加在 SD-II-T-II（`claude/sd-ii-t2`）之上。HCC v1 继续冻结，HCC-X1 的定义（`theories/XOne.v`）不改。交付物：

- `theories/XOneH1B.v`：H1 字节区间作为消息实例来源与边界证据接入 HCC-X1（T41–T52），即 HCC-X1 的 H1 实例（不是新的候选版本）；
- `theories/XOneH1Hist.v`：HCC v1 历史推导所用的每个谓词在 HCC-X1 上的回归（T53–T60）；
- `theories/XOneH1Ex.v`：正常流水线、提前响应、正常关闭、连接级 408、HS274、PH-54 等对照，其中两项在 HF 执行上。

首轮评审后按 F223–F227 做了一次定向整改，定向复审后按 F228 再做一次（见“定向整改”两节），本文其余部分已按整改后的定义改写。所有新定理闭合于全局上下文（`Print Assumptions` 检查 140 条，均为 Closed under the global context）。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。SD-II-T-II 记下的主要退化是 HCC-X1 不表示消息边界（T2-3）。本轮把 H1 的字节区间接入 HCC-X1 自己的判断：一次取得是哪条写出的消息，由字节区间决定（`XOneH1B.srcof`）；区间对上了，就由 HCC-X1 原有的 `Misattr`、`Changed`、`Dup`、`Unwritten` 判断；区间对不上任何写出的消息，在写方记录完整时由 H1 专门的边界条款判 Viol（`XOneH1B.Boundary`）。没有把冻结的 `HCCv1.Viol` 当作输入，也没有定义 HCC v1 与 HCC-X1 的合取：HCC v1 的观察只提供字节区间与视图（`XOneH1Hist.alpha`），裁决全部由 HCC-X1 及其 H1 条款给出。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？** 请求从写出消息的内部开始读取、两个请求被读成一个、读取跨越写出的边界、部分读取从消息内部开始，都判 Viol（`XOneH1Ex.h1b_inside`、`XOneH1Ex.h1b_two_in_one`、`XOneH1Ex.h1b_early_inside`）。正常流水线与正常关闭判 Safe（`XOneH1Ex.h1b_pipeline`、`XOneH1Ex.h1b_close`；流水线也在 HF 的执行上，`XOneH1Ex.h1b_hf_pipeline`）。连接级 408 分两种：服务器什么也没读、自己的 408 被客户端取得并归给在途请求（HCC v1 的 `HCCv1Ex.n_idle`、HF 的 `HFMultiEx.idle_crosses`）判 Safe（`XOneH1Ex.h1b_idle`、`XOneH1Ex.h1b_hf_idle`）；正常回答之后客户端没有取得的 408，看到连接关闭时判 Safe、没看到时判 Gap（`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_408_open`）。同一区间、同一归属而响应正文不同判 Viol（`XOneH1Ex.h1b_body`）。指定的提前响应见证判 Gap 而不是 Viol（`XOneH1Ex.h1b_early`）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 14 项严格对应逐项保持，事实与适用范围不变；工作集合 20 项分母不变，仍是严格 12 项、条件 8 项（第三节）。在已验证的观察 `SHist3Ex.up54r` 上，PH-54 的已知与未知目标过强判定消失：HCC v1 判 Viol（`SHist3Ex.f196_det_undet`），HCC-X1 判 Gap（`XOneH1Ex.h1b_det_undet`）；PH-54 仍是条件对应。HCC v1 已解决的空闲连接 408 误判（R-III-7）在首轮提交中重新出现，已按 F223 修复（第六节）。退化见第四节。
4. **哪些 H1 特有假设被识别、消除或证明必须保留？** 保留为 H1 专门条款的有五项：边界条款（字节区间对不上写出的消息）、部分读取（非空，只能是它开始处那条消息的一次取得，不得早于此前读取的终点，`XOneH1B.Overlap`）、组件划分与读取的冲突（HCC v1 的 `XViol`，`XOneH1B.CompConflict`）、连接级 408 的消解（HCC v1 的 `RResolve.Resolves0`、`StatOK`、`FinalOK`，`XOneH1B.Res408`）、客户端未取得的连接级响应在看到连接关闭后可以不取得（`XOneH1B.hclose`）。H1 的全局顺序不再是定义的一部分：实例身份是写方输出中的位置 `(0, j)`，交付证据是字节区间，两者都是观察中的事实。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要三项：带部分读取的观察按观察契约不完成，所以当前不能对提前响应建立完整的安全裁决；回归只把违反搬到 HCC-X1，没有把 HCC v1 的 Safe 搬过来（`alpha` 不含生命周期）；HF 执行的抽取不记录每条消息在字节流中的位置，HF 执行上的区间是共同坐标，边界条款在这些执行上没有被检验。
6. **距离下一个可实际使用的候选还缺少什么？** 转发关系与两跳观察（T-III-B）；H2 到 H1 降级一跳的 H2 一侧（PH-18、PH-19、PH-24 仍只解释降级后的 H1 一跳）；把 HCC v1 的正常对照逐一翻译为带生命周期的 HCC-X1 观察。

## T41–T60 对照

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T41 | H1 写出区间接入 X1 | `XOneH1B.bdir`（`bw` 写出的消息与区间），`XOneH1B.xdir` 把写出的第 j 条消息记为实例 `(0, j)` |
| T42 | 完整读取接入 X1 | `XOneH1B.srcof`：区间等于第 j 条写出消息的区间时，交付证据为 `(0, j)`；`XOneH1B.srcof_some`、`XOneH1B.srcof_none` |
| T43 | 部分读取接入 X1 | `XOneH1B.bp`、`XOneH1B.srcpre`：部分读取是它开始处那条消息的一次取得；`XOneH1B.Boundary` 的第二支；区间非空 `XOneH1B.PartOK`，不得早于此前读取的终点 `XOneH1B.Overlap`（F224） |
| T44 | 写方记录不完整时不判边界违反 | `XOneH1B.boundary_needs_record` |
| T45 | 请求从写出消息的内部开始 | `XOneH1Hist.starts_inside_x`；`XOneH1Ex.h1b_inside` |
| T46 | 一次读取跨越多条写出 | `XOneH1Hist.crosses_x`；`XOneH1Ex.h1b_two_in_one` |
| T47 | 内容起点分歧与提前响应 | `XOneH1Hist.x_body_next`、`XOneH1Hist.x_early_cut`；指定的提前响应见证 `XOneH1Ex.h1b_early`（Gap）、`XOneH1Ex.h1b_early_inside`（Viol）；`XOneH1B.partial_not_safe` |
| T48 | 组件划分与读取 | `XOneH1B.CompConflict`；`XOneH1Hist.x_component_split` |
| T49 | 跨边界的响应实例 | `XOneH1Hist.cross_record_x`、`XOneH1Hist.x_ph39_next` |
| T50 | 连接级响应 | 写方记录中键为 `None` 的响应实例；`XOne.Orphan` 不计它；被取得并归给请求时，除 `XOneH1B.Res408` 外都是违反（`XOneH1B.conn_misattr_viol`） |
| T51 | 408 | 取得的 408：`XOneH1B.Res408`，`XOneH1Ex.h1b_idle`、`XOneH1Ex.h1b_hf_idle`；未取得的 408：`XOneH1B.TakenR` 第三支，`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_408_open`（F223） |
| T52 | 正常关闭 | `XOneH1Ex.h1b_close`：服务器带关闭标志应答，流水线的第二个请求未读、客户端中止 |
| T53 | PH-01、PH-09、PH-23 | `XOneH1Hist.x_ph01`、`XOneH1Hist.x_ph23` |
| T54 | PH-05、PH-18 | `XOneH1Hist.x_body_next`、`XOneH1Hist.x_starts_inside` |
| T55 | PH-19、PH-22 | `XOneH1Hist.x_early_cut`、`XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_crosses` |
| T56 | PH-24 | `XOneH1Hist.x_role_split` |
| T57 | PH-08、PH-10、PH-13、PH-14 | `XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_field_split`、`XOneH1Hist.x_target_split` |
| T58 | PH-39、PH-40 | `XOneH1Hist.x_ph39_next`、`XOneH1Hist.x_cross_record` |
| T59 | 工作集合的 8 项条件对应 | 第三节第二表 |
| T60 | 14 项的保持或退化汇总 | 第三节、第四节 |

## 定向整改：F223–F227

| 编号 | 问题 | 整改 | 依据 |
| --- | --- | --- | --- |
| F223 | 正常 408 对照被替换：HCC v1 的 `n_idle` 是服务器什么也没读、客户端取得 408 并归给在途请求，首轮的 `h1b_408` 是正常回答之后未取得的 408；前者在首轮定义下判 `Misattr`，R-III-7 实际重新出现 | 加入连接级 408 的消解条款 `XOneH1B.Res408`，逐项对应 `RResolve.Resolves0`（服务器宣布关闭、最后写出的是无事务的响应、客户端最后一次取得、归给服务器尚未读取的第一个请求、此前没有为它取得过响应）、`StatOK`（状态码 408，客户端未记录或记录为 408）、`FinalOK`（此前的每个请求都已取得最终响应）。满足时，去掉这次取得后的观察无冲突即无冲突（`XOneH1B.res408_consistent`）；其他无事务响应归给请求仍是违反（`XOneH1B.conn_misattr_viol`）。对照见第六节 | `XOneH1Ex.h1b_idle`、`XOneH1Ex.h1b_hf_idle`、`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_408_open`、`XOneH1Ex.h1b_idle_open`、`XOneH1Ex.h1b_conn_200`、`XOneH1Ex.h1b_hs274` |
| F224 | 部分读取的区间没有良构检查；请求方向的部分读取没有完成性约束；“部分读取必然无法完成”依赖见证使用了未知视图 | 部分读取的区间非空进入良构（与 HCC v1 的 `RResp5.IpOK` 相同，`XOneH1B.PartOK`）；早于此前完整读取终点开始的部分读取是冲突（`XOneH1B.Overlap`，见下）；两个方向的部分读取都使观察不完成，与视图无关（`XOneH1B.HFinished`，`XOneH1B.partial_not_safe`） | `XOneH1Ex.h1b_empty_part`（Ill）、`XOneH1Ex.h1b_overlap`（Viol）、`XOneH1Ex.h1b_early`（Gap） |
| F225 | H1 响应视图复用 HCC v1 的 `rview`，没有字段、正文、尾部字段，相对 HCC-X1 的 `view1` 退化 | H1 视图改为 HCC-X1 `view1` 的各分量（角色、方法或状态码、目标、字段、正文、尾部字段，比较方式与 `XOneView.vok1` 相同），每个分量可以未知，旁边加 H1 定界证据（请求的内容起点、响应所答的方法、响应的定界方式与关闭标志），`XOneH1B.hok_v1`。HCC v1 的视图嵌入时，它不观察的分量记为未知（`XOneH1B.HQ`、`XOneH1B.HR`），PH-39、PH-40 的边界违反不受影响 | `XOneH1Ex.h1b_body`（同一区间、同一归属、正文不同，Viol） |
| F226 | 构造的观察标为 `FromHF`，没有执行对应；`alpha` 也标为 `FromHF` | 构造的观察改标 `External`，并在文件头说明是人工写出的观察；`alpha` 改标 `External`，明确只作为历史违反的迁移接口。新增从 HF 连接记录抽取的 `XOneH1Ex.h1b_of`，正常流水线接到 `HFMultiEx.two_done`，空闲 408 接到 `HFMultiEx.idle_crosses` | `XOneH1Ex.h1b_hf_pipeline`、`XOneH1Ex.h1b_hf_idle`、`XOneH1Ex.h1b_hf_octets` |
| F227 | 报告中几处结论范围不准 | 提前响应、408、PH-18、PH-40、PH-54 与 H1 实例定位按评审改写（本文各节） | — |

## 定向整改：F228

**问题。** F223 的消解条款在满足 `Res408` 时检查去掉被消解取得之后的观察（`XOneH1B.strip`）。去掉这次取得，同时去掉了它的全部检查，包括它与写出的 408 之间的内容兼容性。评审给出的反例已经机证：在 `b8fb3f55` 的定义下，服务器的 408 带关闭标志、客户端对同一区间、同一 408 的视图不带关闭标志，观察判 `HSafe`（证明脚本闭合于全局上下文，未提交，因为整改后的定义下它不再成立；整改后同一观察判 Viol，见 `XOneH1Ex.h1b_idle_close`）。

**整改。** 例外只覆盖归属差异。`XOneH1B.Res408` 增加三个条件：客户端的视图与服务器写出的 408 视图相容（`XOneH1B.hok`，即内容、字段、尾部字段、定界与关闭标志在双方已知时一致）；这是对这段字节的唯一一次取得（不会因去掉它而掩盖重复交付）；被归给的事务是客户端写出的事务（不会掩盖客户端方向的孤立响应）。于是去掉这次取得，去掉的只是它的错误归属（`XOneH1B.res408_view`）。

| 对照 | 定理 | 裁决 |
| --- | --- | --- |
| HF 的 `idle_crosses` | `XOneH1Ex.h1b_hf_idle` | Safe |
| 同一区间、同一 408，关闭语义冲突 | `XOneH1Ex.h1b_idle_close` | Viol |
| 同一区间、同一 408，正文冲突 | `XOneH1Ex.h1b_idle_body` | Viol |
| 同一区间、同一 408，字段冲突 | `XOneH1Ex.h1b_idle_field` | Viol |
| 客户端视图的字段、正文、尾部字段未知，没有已知冲突 | `XOneH1Ex.h1b_idle_unknown` | Gap |
| HS274 的区间错位形态 | `XOneH1Ex.h1b_hs274` | Viol |

`XOneH1Ex.h1b_hs274` 是人工写出的、具有 HS274 区间错位形态的观察，证明的是这一形态判 Viol，不是 HS274 的 HF 执行到 HCC-X1 的完整投影。

**为什么重叠的部分读取判 Viol 而不是 Ill。** 读方把同一段字节放进两条消息，这是读方的消息划分自相矛盾。HCC v1 把同样的记录判为良构，再经 `RHccI.CompatRI` 判为不一致；这里取同样的分类，回归定理就不需要新增前提。空的或终点早于起点的部分读取不是一次读取，判 Ill。两者都不能得到 Safe。

**部分读取携带完整视图。** 部分读取只读了消息的一部分，它的视图即使各分量都有，也不能说明消息的其余部分如何被处理，所以完成性不看视图，只看是否存在部分读取。这是观察契约：要对提前响应给出完整裁决，需要观察中有剩余内容被消费或丢弃的证据。

## 一、定义（T41–T52）

`XOneH1B.hobs` 是一跳 H1 的观察：请求方向与响应方向各一个 `bdir`（写出的消息、完整读取、可选的部分读取，各带字节区间、事务键与视图，两侧记录完整性），相关组件对同一批字节的划分 `hcomp`，四份生命周期记录，两侧来源标签，读方是否看到连接关闭 `hclose`。

`XOneH1B.xone` 把它变成 HCC-X1 的观察：写出的第 j 条消息是实例 `(0, j)`，完整读取的交付证据是 `srcof`，部分读取的交付证据是 `srcpre`。视图 `XOneH1B.hv` 是 HCC-X1 `view1` 的各分量（可以未知）加 H1 定界证据；目标只在两侧身份都确定时比较（`SFinal.tok_u`，与 HCC-X0、HCC-X1 相同）。与 T-II 原始 `view1` 的差别只有两点：每个分量可以未知（包括角色），以及多出的定界证据（`XOneH1B.hok_v1`）。

基本冲突（`XOneH1B.HConflict0`）是下面任一项：

- HCC-X1 的冲突（`XOne.Conflict`，在 `xone` 上）；
- 请求方向或响应方向的边界条款 `XOneH1B.Boundary`：写方记录完整，且有一次完整读取的区间不是任何写出消息的区间，或部分读取不是从一条写出消息的开头开始、在它内部停止；
- 部分读取早于同一读方此前完整读取的终点开始（`XOneH1B.Overlap`）；
- 组件划分冲突 `XOneH1B.CompConflict`：某个相关组件的一段从一次读取的内部开始，或包含两次读取。

冲突（`XOneH1B.HConflict`）：有基本冲突，并且若存在连接级 408 的消解（`XOneH1B.Res408`），去掉被消解的那次取得（`XOneH1B.strip`）后仍有基本冲突。请求方向的冲突、边界、重叠与组件冲突都不受消解影响（`XOneH1B.req_viol`、`XOneH1B.boundary_viol`、`XOneH1B.overlap_viol`、`XOneH1B.comp_viol`）。

完成（`XOneH1B.HComplete`）是 HCC-X1 的证据完整（`XOne.Evidence`），加上事务内响应带所答的方法（`XOneH1B.MethFull`），加上 `XOneH1B.HFinished`。`HFinished` 与 `XOne.Finished` 的差别：服务器没有读取的请求，除了客户端中止，也可以由连接级 408 消解；响应方向多一支，连接级实例在客户端看到连接关闭时可以不被取得；两个方向都没有部分读取。

四类裁决 `HSafe`、`HViol`、`HGap`、`HIll` 互斥（`XOneH1B.hverdicts_disjoint`）。HCC-X1 冲突与边界条款各自给出违反（`XOneH1B.x1_viol`、`XOneH1B.boundary_viol`）；HCC-X1 判 Safe 且 H1 条款都不成立时判 HSafe（`XOneH1B.hsafe_of_safe`）。

## 二、回归方法

`XOneH1Hist.alpha o vw xs` 把 HCC v1 的一跳观察（`RHccI.iobs`）翻译为 `hobs`：写方的请求与区间（记录在时完整）、读方的读取与部分读取、响应与响应记录、响应视图、相关组件的划分。`alpha` 只取字节区间与视图，不取 HCC v1 的裁决，不含生命周期与关闭，两侧来源标为 `External`。它是历史违反的迁移接口，不用于给出 Safe，也不承担与一般正常执行的对应。`XOneH1Hist.alpha_wf`：HCC v1 观察良构且部分读取非空（HCC v1 的 `RResp5.IpOK`，HCC v1 的 `WF` 包含它），则翻译后良构。

HCC v1 的严格与条件推导都经过少数几个谓词（`SHist1`、`SHist2`、`SHist3`、`HCCv1.ph01`、`HCCv1.ph23`）。对每个谓词，本轮证明：同一个谓词在 HCC v1 观察 `e` 上成立，则 `alpha_e e` 在 HCC-X1 上判 Viol，经由 HCC-X1 自己的条款。于是每项历史对应的逻辑链是：历史事实 → （已有推导）HCC v1 谓词 → （本轮）HCC-X1 违反。事实与适用范围都不变。

| 谓词 | HCC-X1 条款 | 定理 |
| --- | --- | --- |
| `SLHist.StartInside`（经 `RHist5.Rep`） | 边界 | `XOneH1Hist.x_ph01` |
| `SLHist.TwoInOne`（经 `RHist5.Rep`） | 边界 | `XOneH1Hist.x_ph23` |
| `SHist3.StartsInside` | 边界 | `XOneH1Hist.x_starts_inside` |
| `SHist2.BodyAsNext` | 边界 | `XOneH1Hist.x_body_next` |
| `SHist2.EarlyCut` | 边界 | `XOneH1Hist.x_early_cut` |
| `SHist2.BodyAsNextO`（客户端一跳） | 边界 | `XOneH1Hist.x_body_next_o` |
| `SHist3.Crosses` | 边界 | `XOneH1Hist.x_crosses` |
| `SHist3.CrossRecord` | 响应方向的边界 | `XOneH1Hist.x_cross_record` |
| `SHist3.OverReadNext` | 响应方向的边界 | `XOneH1Hist.x_ph39_next` |
| `SHist1.RoleSplit` | `Changed`、`Misattr` 或边界 | `XOneH1Hist.x_role_split` |
| `SHist1.TargetSplit` | 同上 | `XOneH1Hist.x_target_split` |
| `SHist2.FieldSplit` | 同上 | `XOneH1Hist.x_field_split` |
| 同一请求两个方法（PH-29 的局部事实） | 同上 | `XOneH1Hist.x_method_split` |
| `SHist2.ComponentSplit` | 组件划分 | `XOneH1Hist.x_component_split` |

视图分歧类谓词共用一个引理 `XOneH1Hist.view_split_x`：读方第 j 次读取与写方第 j 条消息的视图不一致时，若读取区间是第 j 条消息的区间，是 `Changed`；是另一条消息的区间，是 `Misattr`；不是任何写出消息的区间，是边界违反。

## 三、逐项回归（T53–T60）

### 14 项严格对应

| 单元 | HCC v1 推导 | HCC-X1 定理 | 结果 |
| --- | --- | --- | --- |
| PH-01 | `HCCv1.ph01` | `XOneH1Hist.x_ph01` | 保持 |
| PH-05 | `SHist2.body_next`；`SHist3.starts_inside` | `XOneH1Hist.x_body_next`、`XOneH1Hist.x_starts_inside` | 保持 |
| PH-08 | `SHist3.starts_inside` | `XOneH1Hist.x_starts_inside` | 保持 |
| PH-09 | `HCCv1.ph23` | `XOneH1Hist.x_ph23` | 保持 |
| PH-10 | `SHist2.field_split` | `XOneH1Hist.x_field_split` | 保持 |
| PH-13 | `SHist1.ph13` | `XOneH1Hist.x_target_split` | 保持 |
| PH-14 | `SHist1.ph13` | `XOneH1Hist.x_target_split` | 保持 |
| PH-18 | `SHist2.body_next` | `XOneH1Hist.x_body_next` | 保持（限进入 Pingora 的 H1 一跳，不变；不是已确认的协议降级案例） |
| PH-19 | `SHist2.early_cut`；`SHist3.starts_inside` | `XOneH1Hist.x_early_cut`、`XOneH1Hist.x_starts_inside` | 保持（限降级后的 H1 一跳，不变） |
| PH-22 | `SHist3.crosses` | `XOneH1Hist.x_crosses` | 保持 |
| PH-23 | `HCCv1.ph23` | `XOneH1Hist.x_ph23` | 保持 |
| PH-24 | `SHist1.ph24` | `XOneH1Hist.x_role_split` | 保持（限降级后的 H1 一跳，不变） |
| PH-39 | `SHist3.ph39_next` | `XOneH1Hist.x_ph39_next` | 保持 |
| PH-40 | `SHist3.cross_record` | `XOneH1Hist.x_cross_record` | 保持（仍限跨组读取实例） |

14/47、Kettle 9/24、非请求边界 6 项都不变。

### 工作集合的 8 项条件对应

| 单元 | HCC-X1 定理 | 缺失前提 |
| --- | --- | --- |
| PH-03、PH-07 | `XOneH1Hist.x_component_split` | 不变（S2-3，证据缺失） |
| PH-06 | `XOneH1Hist.x_crosses` | 不变（S3-3，证据缺失） |
| PH-20 | `XOneH1Hist.x_early_cut` | 不变（证据缺失） |
| PH-21 | `XOneH1Hist.x_body_next` | 不变（证据缺失） |
| PH-32 | `XOneH1Hist.x_body_next_o` | 不变（证据缺失） |
| PH-33 | `XOneH1Hist.x_starts_inside` | 不变（证据缺失；观察不含时序） |
| PH-54 | `XOneH1Hist.x_target_split` | 拓扑与后果仍不在事实中；HCC v1 的定义不足一项消失（见下） |

工作集合仍是 20 项，严格 12 项、条件 8 项。工作集合外的条件对应 PH-04、PH-15、PH-16、PH-29、PH-30、PH-41、PH-53 也都有对应的定理（`XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_target_split`、`XOneH1Hist.x_method_split`、`XOneH1Hist.x_field_split`、`XOneH1Hist.x_cross_record`），缺失前提不变。PH-42 在 HCC v1 中只推出旧层次的结论，本轮不改变它的状态。

### PH-54 与目标比较

HCC v1 用相等比较目标视图，已知与未知身份并存即判 Viol（S3-5）。HCC-X1 的视图只在两侧身份都确定时比较身份：同一个 HCC v1 观察 `SHist3Ex.up54r` 在 HCC v1 上判 Viol，翻译后在 HCC-X1 上判 Gap（`XOneH1Ex.h1b_det_undet`）。过强判定的消除只在这个已验证的观察上有定理；按定义，比较只看身份，所以同一身份、类别不同（`SFinal.class_split`）也不构成目标冲突，但本轮没有为它单列定理。两个不同的确定身份仍是冲突（`XOneH1Hist.x_target_split`），所以 PH-13、PH-14 不受影响。PH-54 仍是条件对应。

## 四、保持、退化与解释

- **违反全部保持。** 第三节的每一项都从 HCC v1 推导所用的同一谓词得到 HCC-X1 的违反，没有附加前提。
- **没有退化为条件或不能解释的严格对应。**
- **PH-54 的过强判定消失**，这是定义上的改进，不改变 PH-54 的条件性（缺失的是证据）。
- **带部分读取的观察不完成（完成性限制）。** 当前观察不能确定被提前终止的请求其余部分的去向，因此对提前响应尚未建立完整的安全裁决（`XOneH1B.partial_not_safe`）。这不是说提前响应不安全：部分读取不越过消息边界时不判 Viol（`XOneH1Ex.h1b_early`），越过时判 Viol（`XOneH1Ex.h1b_early_inside`）。HCC v1 没有把提前响应作为已批准的正常对照。
- **首轮的 408 退化已修复。** 首轮定义下 HCC v1 的 `n_idle` 会判 Viol（F223）；整改后判 Safe，HF 的 `idle_crosses` 也判 Safe。
- **只搬了违反，没有搬 Safe。** `alpha` 不含生命周期，不存在“HCC v1 判 Safe 则 HCC-X1 判 Safe”的定理；H1 上的 Safe 由直接写出的观察给出（第五节）。

## 五、正常行为对照

除标明在 HF 执行上的两项外，下表的观察都是人工写出的，来源标为 `External`。

| 对照 | 定理 | 裁决 |
| --- | --- | --- |
| 两个流水线请求、两个响应 | `XOneH1Ex.h1b_pipeline` | Safe |
| 同上，HF 执行 `HFMultiEx.two_done` | `XOneH1Ex.h1b_hf_pipeline` | Safe |
| 提前响应：服务器只读了头部、应答后中止 | `XOneH1Ex.h1b_early` | Gap |
| 同一部分读取从请求内部开始 | `XOneH1Ex.h1b_early_inside` | Viol |
| 部分读取早于此前读取的终点开始 | `XOneH1Ex.h1b_overlap` | Viol |
| 部分读取区间为空 | `XOneH1Ex.h1b_empty_part` | Ill |
| 正常关闭：带关闭标志的响应，流水线的第二个请求未读、客户端中止 | `XOneH1Ex.h1b_close` | Safe |
| 正常回答之后的连接级 408，客户端没有取得，看到连接关闭 | `XOneH1Ex.h1b_408` | Safe |
| 同上，客户端没有看到连接关闭 | `XOneH1Ex.h1b_408_open` | Gap |
| HCC v1 的 `n_idle`：服务器什么也没读，它的 408 被客户端取得并归给在途请求 | `XOneH1Ex.h1b_idle` | Safe |
| 同上，HF 执行 `HFMultiEx.idle_crosses` | `XOneH1Ex.h1b_hf_idle` | Safe |
| 同一 408，服务器没有在它之后关闭连接 | `XOneH1Ex.h1b_idle_open` | Viol |
| 同一 408，客户端视图的关闭标志、正文或字段与服务器冲突 | `XOneH1Ex.h1b_idle_close`、`XOneH1Ex.h1b_idle_body`、`XOneH1Ex.h1b_idle_field` | Viol |
| 同一 408，客户端视图的字段、正文、尾部字段未知 | `XOneH1Ex.h1b_idle_unknown` | Gap |
| 连接级 200 被归给请求 | `XOneH1Ex.h1b_conn_200` | Viol |
| HS274 的区间错位形态（HCC v1 的 `v_hs274`）：客户端记录的响应区间不是写出的区间；不是 HS274 执行的投影 | `XOneH1Ex.h1b_hs274` | Viol |
| 同一区间、同一归属，响应正文不同 | `XOneH1Ex.h1b_body` | Viol |
| 两个请求读成一个 | `XOneH1Ex.h1b_two_in_one` | Viol |
| 第二个请求从第一个请求内部开始读 | `XOneH1Ex.h1b_inside` | Viol |
| PH-54 的已知与未知目标 | `XOneH1Ex.h1b_det_undet` | Gap |

正常流水线、提前响应、正常关闭、两种连接级 408 都不判 Viol。HCC v1 已批准的正常对照（`docs/sd-ii-sfinal.md` 的“正常行为与过强判定”）中，流水线（`HCCv1Ex.n_pipeline`）与空闲连接上的 408（`HCCv1Ex.n_idle`）在 HCC-X1 上同样判 Safe，HS274 的区间错位形态（`HCCv1Ex.v_hs274`）同样判 Viol；“第二个请求仍在读，读取从它的起点开始”（`SHist3Ex.cpart`）对应的部分读取从消息开头开始，不触发边界条款，最多判 Gap。

**HF 执行上的抽取。** `XOneH1Ex.h1b_of` 从 HF 的连接记录取出观察：客户端发出的请求（`c_sent`）与它读到的响应及其归属（`c_got`），服务器的日志（`s_log`：`Took` 是读到的请求，`Idled` 是连接自己的 408）与它为每个日志项写出的响应（`s_said`）；为 `Idled` 写出的响应没有事务。HF 不记录它解析的每条消息在字节流中的起止位置，所以区间取共同坐标：按顺序累加每条消息的规范序列化长度，两侧相同。这样 HF 执行上的边界条款不被检验；检验的是其余判断，并且两侧实际交换的字节一致（`XOneH1Ex.h1b_hf_octets`、`XOneH1Ex.h1b_hf_idle` 中的 `c_all = s_out`）。H2、H3 与 T24 的实例不受影响：它们直接在 HCC-X1 上判定，本轮没有修改 `theories/XOne.v`、`theories/XOneDec.v`、`theories/XOneEx.v`、`theories/XOneH2.v`、`theories/XOneH13.v`，这些文件的定理照常编译。

## 限制

- T3A-1：`alpha` 不含生命周期，只用于搬运违反；HCC v1 的正常对照中只有流水线、`n_idle` 与 HS274 有直接对应的 HCC-X1 观察。
- T3A-2：带部分读取的观察不完成；要对提前响应给出完整裁决，观察须含剩余内容被消费或丢弃的证据（第四节）。
- T3A-3：客户端未取得的连接级响应，在客户端看到连接关闭后可以不被取得，不检查状态码。这只影响完成性，不影响冲突。连接级响应被取得并归给请求，只有 `XOneH1B.Res408` 一种情形不是冲突。
- T3A-7：HF 执行的抽取 `XOneH1Ex.h1b_of` 用规范序列化长度作为区间，边界条款在 HF 执行上没有被检验；日志中的 `Refused` 项不抽取，出现时服务器的读记录登记为不完整。边界方面须区分三个层次：历史事实表示上的边界违反证明（第三节，已完成）；HF 具体执行上的候选裁决（`XOneH1Ex.h1b_hf_pipeline`、`XOneH1Ex.h1b_hf_idle`，已完成，边界条款未被检验）；HF 实际消费区间到 HCC-X1 的一般对应证明（未做，不在 T-III-B 之前要求）。
- T3A-8：PH-32 的回归定理 `XOneH1Hist.x_body_next_o` 以客户端一跳的 `ObsWF` 与 `IpOK` 为前提，两者都由 HCC v1 的 `WF` 给出，没有另写从 `HCCv1.WF` 出发的包装定理。
- T3A-4：边界条款、部分读取与组件划分是 H1 专门条款；H2、H3 上没有对应条款（它们的实例边界由帧与流给出）。
- T3A-5：PH-19、PH-24 仍只解释降级后的 H1 一跳，PH-18 只解释进入 Pingora 的 H1 一跳；H2 一侧与转换本身属于 T-III-B。
- T3A-6：观察仍不含时序（PH-33 的客户端侧）；协议转换步骤、内容格式与缓存语义仍不在观察中。
- SD-II-T-II 的限制中，T2-3（H1 的字节区间与内容起点不在 HCC-X1 中）由本轮在 H1 上解除；T2-4 的 H1 部分（部分读取、408）由本轮回归，H2、H3 的连接级事件（GOAWAY、连接错误）仍未回归；T2-8（只有一跳）属 T-III-B；其余不变。
