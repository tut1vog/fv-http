# SD-II-T-III-A：HTTP/1.1 字节区间接入 HCC-X1，历史解释能力回归

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II-T-II 定向复审批准的 T41–T60 进行，叠加在 SD-II-T-II（`claude/sd-ii-t2`）之上。HCC v1 继续冻结，HCC-X1 的定义（`theories/XOne.v`）不改。交付物：

- `theories/XOneH1B.v`：H1 字节区间作为消息实例来源与边界证据接入 HCC-X1（T41–T52）；
- `theories/XOneH1Hist.v`：HCC v1 历史推导所用的每个谓词在 HCC-X1 上的回归（T53–T60）；
- `theories/XOneH1Ex.v`：正常流水线、提前响应、正常关闭、合法 408 与 PH-54 的对照。

所有新定理闭合于全局上下文（`Print Assumptions` 检查 113 条，均为 Closed under the global context）。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。SD-II-T-II 记下的主要退化是 HCC-X1 不表示消息边界（T2-3）。本轮把 H1 的字节区间接入 HCC-X1 自己的判断：一次取得是哪条写出的消息，由字节区间决定（`XOneH1B.srcof`）；区间对上了，就由 HCC-X1 原有的 `Misattr`、`Changed`、`Dup`、`Unwritten` 判断；区间对不上任何写出的消息，在写方记录完整时由 H1 专门的边界条款判 Viol（`XOneH1B.Boundary`）。没有把冻结的 `HCCv1.Viol` 当作输入，也没有定义 HCC v1 与 HCC-X1 的合取：HCC v1 的观察只提供字节区间与视图（`XOneH1Hist.alpha`），裁决全部由 HCC-X1 及其 H1 条款给出。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？** 请求从写出消息的内部开始读取、两个请求被读成一个、读取跨越写出的边界、部分读取从消息内部开始，都判 Viol（`XOneH1Ex.h1b_inside`、`XOneH1Ex.h1b_two_in_one`、`XOneH1Ex.h1b_early_inside`）。正常流水线与正常关闭判 Safe（`XOneH1Ex.h1b_pipeline`、`XOneH1Ex.h1b_close`），合法的 408 在客户端看到连接关闭时判 Safe、没看到时判 Gap（`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_408_open`），提前响应判 Gap 而不是 Viol（`XOneH1Ex.h1b_early`）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 14 项严格对应逐项保持，事实与适用范围不变；工作集合 20 项分母不变，仍是严格 12 项、条件 8 项（第三节）。PH-54 的已知与未知目标过强判定在 HCC-X1 上消失：同一个 HCC v1 观察，HCC v1 判 Viol（`SHist3Ex.f196_det_undet`），HCC-X1 判 Gap（`XOneH1Ex.h1b_det_undet`）。退化见第四节。
4. **哪些 H1 特有假设被识别、消除或证明必须保留？** 保留为 H1 专门条款的有三项：边界条款（字节区间对不上写出的消息）、部分读取（只能是它开始处那条消息的一次取得）、组件划分与读取的冲突（HCC v1 的 `XViol`，`XOneH1B.CompConflict`）。408 例外改为读方看到连接关闭这一记录事实（`XOneH1B.hclose`）。H1 的全局顺序不再是定义的一部分：实例身份是写方输出中的位置 `(0, j)`，交付证据是字节区间，两者都是观察中的事实。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要两项：提前响应只能判 Gap，不能判 Safe；回归只把违反搬到 HCC-X1，没有把 HCC v1 的 Safe 搬过来（`alpha` 不含生命周期）。
6. **距离下一个可实际使用的候选还缺少什么？** 转发关系与两跳观察（T-III-B）；H2 到 H1 降级一跳的 H2 一侧（PH-18、PH-19、PH-24 仍只解释降级后的 H1 一跳）；把 HCC v1 的正常对照逐一翻译为带生命周期的 HCC-X1 观察。

## T41–T60 对照

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T41 | H1 写出区间接入 X1 | `XOneH1B.bdir`（`bw` 写出的消息与区间），`XOneH1B.xdir` 把写出的第 j 条消息记为实例 `(0, j)` |
| T42 | 完整读取接入 X1 | `XOneH1B.srcof`：区间等于第 j 条写出消息的区间时，交付证据为 `(0, j)`；`XOneH1B.srcof_some`、`XOneH1B.srcof_none` |
| T43 | 部分读取接入 X1 | `XOneH1B.bp`、`XOneH1B.srcpre`：部分读取是它开始处那条消息的一次取得；`XOneH1B.Boundary` 的第二支 |
| T44 | 写方记录不完整时不判边界违反 | `XOneH1B.boundary_needs_record` |
| T45 | 请求从写出消息的内部开始 | `XOneH1Hist.starts_inside_x`；`XOneH1Ex.h1b_inside` |
| T46 | 一次读取跨越多条写出 | `XOneH1Hist.crosses_x`；`XOneH1Ex.h1b_two_in_one` |
| T47 | 内容起点分歧与提前响应 | `XOneH1Hist.x_body_next`、`XOneH1Hist.x_early_cut`；`XOneH1Ex.h1b_early`（Gap）、`XOneH1Ex.h1b_early_inside`（Viol） |
| T48 | 组件划分与读取 | `XOneH1B.CompConflict`；`XOneH1Hist.x_component_split` |
| T49 | 跨边界的响应实例 | `XOneH1Hist.cross_record_x`、`XOneH1Hist.x_ph39_next` |
| T50 | 连接级响应 | 写方记录中键为 `None` 的响应实例；`XOne.Orphan` 不计它 |
| T51 | 408 | `XOneH1B.TakenR` 第三支（连接级实例未被取得，读方看到连接关闭）；`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_408_open` |
| T52 | 正常关闭 | `XOneH1Ex.h1b_close`：服务器带关闭标志应答，流水线的第二个请求未读、客户端中止 |
| T53 | PH-01、PH-09、PH-23 | `XOneH1Hist.x_ph01`、`XOneH1Hist.x_ph23` |
| T54 | PH-05、PH-18 | `XOneH1Hist.x_body_next`、`XOneH1Hist.x_starts_inside` |
| T55 | PH-19、PH-22 | `XOneH1Hist.x_early_cut`、`XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_crosses` |
| T56 | PH-24 | `XOneH1Hist.x_role_split` |
| T57 | PH-08、PH-10、PH-13、PH-14 | `XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_field_split`、`XOneH1Hist.x_target_split` |
| T58 | PH-39、PH-40 | `XOneH1Hist.x_ph39_next`、`XOneH1Hist.x_cross_record` |
| T59 | 工作集合的 8 项条件对应 | 第三节第二表 |
| T60 | 14 项的保持或退化汇总 | 第三节、第四节 |

## 一、定义（T41–T52）

`XOneH1B.hobs` 是一跳 H1 的观察：请求方向与响应方向各一个 `bdir`（写出的消息、完整读取、可选的部分读取，各带字节区间、事务键与视图，两侧记录完整性），相关组件对同一批字节的划分 `hcomp`，四份生命周期记录，两侧来源标签，读方是否看到连接关闭 `hclose`。

`XOneH1B.xone` 把它变成 HCC-X1 的观察：写出的第 j 条消息是实例 `(0, j)`，完整读取的交付证据是 `srcof`，部分读取的交付证据是 `srcpre`。视图是 HCC v1 的请求视图与响应视图；目标只在两侧身份都确定时比较（`XOneH1B.qok1` 用 `SFinal.tok_u`，与 HCC-X0、HCC-X1 相同）。

冲突（`XOneH1B.HConflict`）是下面任一项：

- HCC-X1 的冲突（`XOne.Conflict`，在 `xone` 上）；
- 请求方向或响应方向的边界条款 `XOneH1B.Boundary`：写方记录完整，且有一次完整读取的区间不是任何写出消息的区间，或部分读取不是从一条写出消息的开头开始、在它内部停止；
- 组件划分冲突 `XOneH1B.CompConflict`：某个相关组件的一段从一次读取的内部开始，或包含两次读取。

完成（`XOneH1B.HComplete`）是 HCC-X1 的证据完整（`XOne.Evidence`），加上事务内响应带方法（`XOneH1B.MethFull`），加上 `XOneH1B.HFinished`：它与 `XOne.Finished` 相同，只是响应方向的“每个写出的实例都被取得或其事务中止”多了一支，连接级实例在读方看到连接关闭时可以不被取得（408）。部分读取的视图没有完整内容，所以带部分读取的观察不会完成。

四类裁决 `HSafe`、`HViol`、`HGap`、`HIll` 互斥（`XOneH1B.hverdicts_disjoint`）。HCC-X1 冲突与边界条款各自给出违反（`XOneH1B.x1_viol`、`XOneH1B.boundary_viol`）；HCC-X1 判 Safe 且 H1 条款都不成立时判 HSafe（`XOneH1B.hsafe_of_safe`）。

## 二、回归方法

`XOneH1Hist.alpha o vw xs` 把 HCC v1 的一跳观察（`RHccI.iobs`）翻译为 `hobs`：写方的请求与区间（记录在时完整）、读方的读取与部分读取、响应与响应记录、响应视图、相关组件的划分。`alpha` 只取字节区间与视图，不取 HCC v1 的裁决，也不含生命周期，所以只用于把违反搬过来，不用于给出 Safe。`XOneH1Hist.alpha_wf`：HCC v1 观察良构，则翻译后良构。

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
| PH-18 | `SHist2.body_next` | `XOneH1Hist.x_body_next` | 保持（限进入 Pingora 的 H1 一跳，不变） |
| PH-19 | `SHist2.early_cut`；`SHist3.starts_inside` | `XOneH1Hist.x_early_cut`、`XOneH1Hist.x_starts_inside` | 保持（限降级后的 H1 一跳，不变） |
| PH-22 | `SHist3.crosses` | `XOneH1Hist.x_crosses` | 保持 |
| PH-23 | `HCCv1.ph23` | `XOneH1Hist.x_ph23` | 保持 |
| PH-24 | `SHist1.ph24` | `XOneH1Hist.x_role_split` | 保持（限降级后的 H1 一跳，不变） |
| PH-39 | `SHist3.ph39_next` | `XOneH1Hist.x_ph39_next` | 保持 |
| PH-40 | `SHist3.cross_record` | `XOneH1Hist.x_cross_record` | 保持 |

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

HCC v1 用相等比较目标视图，已知与未知身份并存即判 Viol（S3-5）。HCC-X1 的视图只在两侧身份都确定时比较身份：同一个 HCC v1 观察 `SHist3Ex.up54r` 在 HCC v1 上判 Viol，翻译后在 HCC-X1 上判 Gap（`XOneH1Ex.h1b_det_undet`）。两个不同的确定身份仍是冲突（`XOneH1Hist.x_target_split`），所以 PH-13、PH-14 不受影响。同一身份、类别不同（`SFinal.class_split`）也不再判冲突。

## 四、保持、退化与解释

- **违反全部保持。** 第三节的每一项都从 HCC v1 推导所用的同一谓词得到 HCC-X1 的违反，没有附加前提。
- **没有退化为条件或不能解释的严格对应。**
- **PH-54 的过强判定消失**，这是定义上的改进，不改变 PH-54 的条件性（缺失的是证据）。
- **提前响应只能判 Gap（新的完成性限制）。** 部分读取的视图没有完整内容，带部分读取的观察不会完成。HCC v1 没有把提前响应作为已批准的正常对照，所以这不是相对已批准基准的退化，但它意味着 HCC-X1 在 H1 上不能证明提前响应是安全的通信。
- **只搬了违反，没有搬 Safe。** `alpha` 不含生命周期，不存在“HCC v1 判 Safe 则 HCC-X1 判 Safe”的定理；H1 上的 Safe 由直接写出的观察给出（第五节）。

## 五、正常行为对照

| 对照 | 定理 | 裁决 |
| --- | --- | --- |
| 两个流水线请求、两个响应 | `XOneH1Ex.h1b_pipeline` | Safe |
| 提前响应：服务器只读了头部、应答后中止 | `XOneH1Ex.h1b_early` | Gap |
| 同一部分读取从请求内部开始 | `XOneH1Ex.h1b_early_inside` | Viol |
| 正常关闭：带关闭标志的响应，流水线的第二个请求未读、客户端中止 | `XOneH1Ex.h1b_close` | Safe |
| 空闲连接上合法的 408，客户端没有读，看到连接关闭 | `XOneH1Ex.h1b_408` | Safe |
| 同一 408，客户端没有看到连接关闭 | `XOneH1Ex.h1b_408_open` | Gap |
| 两个请求读成一个 | `XOneH1Ex.h1b_two_in_one` | Viol |
| 第二个请求从第一个请求内部开始读 | `XOneH1Ex.h1b_inside` | Viol |
| PH-54 的已知与未知目标 | `XOneH1Ex.h1b_det_undet` | Gap |

正常流水线、提前响应、正常关闭、合法 408 都不判 Viol，没有重新引入已知误判。HCC v1 已批准的正常对照（`docs/sd-ii-sfinal.md` 的“正常行为与过强判定”）中，流水线（`HCCv1Ex.n_pipeline`）与空闲连接上的 408（`HCCv1Ex.n_idle`）在 HCC-X1 上同样判 Safe；“第二个请求仍在读，读取从它的起点开始”（`SHist3Ex.cpart`）对应的部分读取从消息开头开始，不触发边界条款，最多判 Gap。H2、H3 与 T24 的实例不受影响：它们直接在 HCC-X1 上判定，本轮没有修改 `theories/XOne.v`、`theories/XOneDec.v`、`theories/XOneEx.v`、`theories/XOneH2.v`、`theories/XOneH13.v`，这些文件的定理照常编译。

## 限制

- T3A-1：`alpha` 不含生命周期，只用于搬运违反；HCC v1 的正常对照没有逐一翻译为 HCC-X1 观察。
- T3A-2：提前响应在 H1 上只能判 Gap（第四节）。
- T3A-3：408 例外取读方看到连接关闭这一记录事实，不检查状态码；任何连接级响应在读方看到关闭后都可以不被取得。这只影响完成性，不影响冲突。
- T3A-4：边界条款、部分读取与组件划分是 H1 专门条款；H2、H3 上没有对应条款（它们的实例边界由帧与流给出）。
- T3A-5：降级案例（PH-18、PH-19、PH-24）仍只解释 H1 一跳，H2 一侧与转换本身属于 T-III-B。
- T3A-6：观察仍不含时序（PH-33 的客户端侧）；协议转换步骤、内容格式与缓存语义仍不在观察中。
- SD-II-T-II 的限制中，T2-3（H1 的字节区间与内容起点不在 HCC-X1 中）由本轮在 H1 上解除；T2-4 的 H1 部分（部分读取、408）由本轮回归，H2、H3 的连接级事件（GOAWAY、连接错误）仍未回归；T2-8（只有一跳）属 T-III-B；其余不变。
