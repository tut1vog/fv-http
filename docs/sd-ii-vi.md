# SD-II-VI：HCC-X v0.2 整合

**状态：SD-II-VI-5（21 项历史回归）用户已批准（PR #872 评审，版本 `505cd4ec`）；v0.2 尚未冻结。** HCC-X v0.1 冻结不变；本阶段只建立整合候选，不应用。不新增评价体系。

## 一、三层结构

按用户的建议，候选分为三层：

| 层次 | 回答的问题 | 判定 | 已整合的候选 |
| --- | --- | --- | --- |
| 观察有效性 | 记录能否代表一次自洽的通信执行 | Invalid（两跳 `UV02.QTIll`） | V-C9（`UCand2.TWFV`） |
| 通信一致性 | 是否已经存在可确认的通信冲突 | Viol（`UV02.QViol`、`UV02.QTViol`） | V-C8（`UViewC.HConflictC`）、V-C2（`UCand.SameStartD`）、V-C9（`UCand2.TConflictV`） |
| 证据完整性 | 是否掌握足够证据确认通信安全 | Safe / Gap（`UV02.QSafe`、`UV02.QGap`） | V-C8（`Res408C`）、V-C1（`UClose.Abandoned`）、V-C7（`UClose.Unconsumed`）、V-C6（`UCand.TCompleteR`） |

## 二、SD-II-VI-1 的结论（`theories/UV02.v`）

| 定理 | 结论 |
| --- | --- |
| `UV02.samestart_conflictC`、`UV02.q_conflict_C` | 写方记录完整时，V-C2 不在 V-C8 的冲突之外增加任何东西；两者只在写方记录不完整时有区别 |
| `UV02.safe_Q`、`UV02.safeC_Q`、`UV02.safeA_Q`、`UV02.safeU_Q` | v0.1 与各单独候选判 Safe 的一跳观察，整合候选仍判 Safe |
| `UV02.tsafe_Q`、`UV02.tsafeR_Q` | 两跳同上 |
| `UV02.qviol_violD` | 整合候选的每个 Viol 都是 v0.1 的 Viol 或 V-C2 新增的 Viol |
| `UV02.viol_out` | v0.1 的 Viol 离开 Viol 的唯一途径是 V-C8 的终止性连接级 408 |
| `UV02.qtviol_tviol`、`UV02.faithful_Q`、`UV02.qtsafe_not_viol` | 两跳：候选 Viol 都是 v0.1 Viol；物理代理的忠实观察上两者一致；v0.1 Viol 不会变成 Safe |
| `UV02.qverdicts_disjoint`、`UV02.qtverdicts_disjoint` | 判定两两互斥 |

**回归（各候选的代表见证在整合后保持各自的判定变化）：**

| 见证 | v0.1 | 整合候选 | 来源 |
| --- | --- | --- | --- |
| `UV02.r_early_viol` | Gap | Viol | V-C2 |
| `UV02.r_abandon_safe` | Gap | Safe | V-C1 |
| `UV02.r_unread_safe` | Gap | 有声明时 Safe，无声明时不是 Safe | V-C7 |
| `UV02.r_head_safe` | Viol | Safe | V-C8 |
| `UV02.r_two_ill` | Viol | 记录无效（冲突诊断保留） | V-C9 |
| `UV02.r_two_kept` | Viol | Viol | V-C9（忠实重建） |

各候选之间没有出现相互抵触：V-C2 只在写方记录不完整时起作用，V-C1 的合法放弃使用部分读取记录，不会触发 V-C2；V-C8 的放宽只针对终止性 408。

## 三、尚未完成（后续步骤）

1. **SD-II-VI-2：接入 HF-X 生命周期事实。** V-C1、V-C6、V-C7 目前仍依赖记录标志（Aborted、声明列表 u）。用户要求以 HF-X 的执行事实支撑：V-C1 对应 `HFXStatus.GivenUp`（须写明最终响应归属 `ri_group g = i`），V-C7 对应 `HFXStatus.Unconsumed`，V-C6 对应 `HFXWhole.Forsaken`。需要的是“记录标志由执行事实推出”的投影定理。RS 移交的 RS-P1（确知未读且以后也不会读）与 V-C7 同类，RS-P2（只凭请求头答复后的了结）与 V-C1 同类。
2. **方法一致性。** `UViewC.MethCons` 暂不进入有效性层：按用户对 F263 的裁决，先区分记录错误与客户端实际用错方法。
3. **目标身份、响应转换、信息性响应**（O-RT-2、O-RT-1、V-12），以及部分消息（O-RT-3、V-14、RS-P4）与代理弃用响应的登记（RS-P3）。
4. **21 项违反证明的完整回归**（L1、L2 走单跳边界与视图条款，L3 见第八节），以及新增 Safe 的四个问题与 `RTOverEx.Keeps` 五项必要检查。
5. **用 HS、IV、RT、RS 的执行验证可满足性**（含 F260）。

## 四、SD-II-VI-2：从 HF-X 运行到 HCC-X 观察（`theories/UHfx.v`，进行中）

按协调者的安排，这条投影由 SD-II 建立，HF-X 只陈述执行事实。RS 的 `RSLedger`、`RSH1`（#866）投影到 `XOne.obs`（不带八位组区间），V-C1、V-C7 所在的一跳候选建在 `XOneH1B.hobs` 上，需要每条消息的八位组区间，所以这里另建 `UHfx.hx`，取法与 `RTObs.hopB` 相同：

- 客户端写出的请求取 `HFXInst.begun`，区间是它在连接上的八位组 `qi_at`、`qi_text`；服务器的读取取 `HFXInst.takes`，区间是该次读取实际消耗的 `tk_from`、`tk_to`；被拒绝的请求记为只知道角色的读取；`Idled` 不算请求；
- 服务器写出的响应取 `HFXInst.gens`（`ri_span`，归在它所属的组下），客户端读取取 `HFXInst.reads_in`（归在客户端交给的请求下）；
- 请求的内容起点 h1st 在本次执行的八位组上量（V-15），不用重新序列化的文本；
- 每端的记录包含该端写过、读过的一切，所以两边记录都是完整的。

| 定理 | 结论 |
| --- | --- |
| `UHfx.unconsumed_proj` | HF-X 的 `HFXStatus.Unconsumed` 推出投影上 V-C7 的条件 `UClose.Unconsumed` |
| `UHfx.never_consumed_verdict` | HF-X 自己的运行 `HFXStatusEx.never_consumed`（请求完整发出、从未被读、连接关闭）：v0.1 判 Gap；有 HF-X 提供的声明时 V-C7 与整合候选判 Safe；没有声明时 V-C7 不判 Safe |
| `UHfx.given_up_parts` | HF-X 的 `HFXStatus.GivenUp`，加上响应为最终响应（状态码不低于 200）且客户端读到，推出 `UClose.Abandoned` 除部分读取以外的各项：服务器没有读取记录、服务器阶段为 Aborted、双方各有该请求的最终响应 |
| `UHfx.read_then_left_proj` | HF-X 的 `read_then_left` 运行在投影上服务器阶段为 Aborted，但请求没有任何读取：缺的正是请求头那一次部分读取 |

**缺口（已向 HF-X 提需求）：** 服务器读了请求头又放弃的请求（`XsHead` 后 `XsDrop`），请求头在服务器输入中的区间不是 HF-X 事件里的事实：`XsHead` 不消耗八位组，也不带位置。投影不编造这段区间，`bp` 暂为空，因此 V-C1 还不能完整由执行推出。此外 `UClose.Abandoned` 要求该请求是客户端写出的最后一个请求、响应状态码不低于 200（`GivenUp` 的 `gu_said` 只要求非 1xx 临时响应，101 不算最终响应），这两条在 `given_up_parts` 中作为前提写明。
**V-C1 补全（待 HF-X-V 合入后提交）：** HF-X 已证明放弃请求的请求头区间（`HFXHeadAt.given_up_span`，原始通信字节，八位组即请求头本身，客户端在同一段写出的也是它）。据此 `UHfxHead.given_up_abandoned` 证明：`GivenUp`、该请求是客户端开始的最后一个请求、服务器写出且客户端读到其最终响应，则投影（部分读取取 HF-X 给出的区间）上成立 V-C1 的合法放弃。该文件依赖 HF-X-V 的 `HFXHeadAt.v`，随其合入后提交。

### 两跳：V-C6（`theories/UHfx2.v`）

HF-X 中间方的执行（`HFXFate.LRun`，`HFXProxy.h1_front`：下游与上游都是 HTTP/1.1）投影为两跳观察 `UHfx2.hx2`（由 `XTwoEx.J11` 判定）：A 跳是下游连接，B 跳是第一条上游连接，各按 `UHfx.hx` 投影；中间方放弃的请求（`HFXFate.leaves`）在 A 跳上的中间方阶段记为 Aborted；转发对来自用手中请求做成的上游请求（`sd_src`），只有全部上游请求都在 0 号连接上时才声明完整；下游响应的来源是中间方自身（Own、InPlace）或中间方读作该响应的上游实例（完整读到的 OfHand）；仍在到达中就转出的响应不列出，来源列表随之声明不完整；被替换、被放弃（`HFXFate.drops`）的上游响应分别记为 Replaced、Abandoned。

| 定理 | 结论 |
| --- | --- |
| `UHfx2.forsaken_abandoned` | 上游请求都在 0 号连接上时，HF-X 的 `HFXWhole.Forsaken`（完整收下、放弃、既未转发也未答复）推出投影上 V-C6 的 `UCand.AbandonedReq` |
| `UHfx2.whole_forsaken_proj` | 在 HF-X 自己的运行 `HFXWholeEx.whole_forsaken` 上成立 |

按 HF-X 的 F07，`Idle` 加 `Left` 不足以说明请求已完整收到（`HFXWholeEx.idle_left_early`），所以这里用的是 `Forsaken`（其中含 `LeftWhole`），没有用 `Idle`。

## 五、RS-II 移交登记（用户 07:32 裁决）

用户接受 RS 的四项移交，分别并入下列 v0.2 候选：

| 移交项 | 内容 | 并入 | 在 SD-II-VI 中的对应 |
| --- | --- | --- | --- |
| RS-P1 | 完整写出、源站永远未读 | V-C7 | `UHfx.unconsumed_proj`（由 HF-X 的 `HFXStatus.Unconsumed` 推出） |
| RS-P2 | 仅凭请求头提前答复后的了结 | V-C1 | `UHfx.given_up_parts`，部分读取区间随 HF-X-V 接上 |
| RS-P3 | 上游响应处置须有记录 | 投影忠实性要求 | `UHfx2.hx2` 的处置表：被替换记 Replaced，被放弃记 Abandoned；来源只取中间方实际读作该响应的上游实例 |
| RS-P4 | 残缺消息 | V-14、O-RT-3 | 第三步统一处理（`RSEx.cut_head_apart` 为永久回归） |

**v0.2 回归：`RSStatusEx.lost_unread` 与 `RSStatusEx.lost_answered`。** 两次执行在用户与代理一侧的观察相同，源站事实不同：前者源站没有读到请求，后者源站读完并生成了 200，但响应没有回到代理。v0.1 在 RS 构造的对应历史上分别判 Gap、Safe（`RSStatusEx.unread_gap`、`RSStatusEx.answered_safe`）。回归要求：

1. 在 v0.2 下重新给出两者的裁决，引用的是同一组对应历史；
2. 如果 V-C7 使 `lost_unread` 也判 Safe，必须同时保留两次执行在源站处理事实上的区别（源站读取字节数、是否生成响应）。安全判定相同，不等于业务处理结果相同；
3. 不假设同一执行的所有忠实对应历史裁决唯一（这是 RS-III 的问题）。

这些名字在 #873 中，待其合入后写成 Rocq 回归。

## 六、SD-II-VI-5：冻结的 21 项违反证明在 v0.2 下回归（`theories/UV02R.v`）

在 v0.2 下，一跳的 v0.1 违反只能经由 V-C8 的连接级 408 离开 Viol（`UV02.viol_out`），两跳的只能经由 V-C9 的记录检查离开。基础引理：请求方向的冲突、两个方向的边界冲突、组件冲突、重叠冲突，在任何良构观察上都是 v0.2 违反（`UV02R.req_Q`、`UV02R.boundary_Q`、`UV02R.comp_Q`、`UV02R.overlap_Q`）。原因是 V-C8 的 408 是响应方向的最后一次读取，且位于写出区间上，去掉它之后，错位的响应读取仍然存在（`UV02R.boundary_stripC`）。逐项回归保留原有前提，结论改为 v0.2 的违反：

| 单元 | 层级 | v0.1 依据 | v0.2 回归 |
| --- | --- | --- | --- |
| PH-01 | L1 | `XOneH1Hist.x_ph01` | `UV02R.x_ph01_Q` |
| PH-05 | L1 | `XOneH1Hist.x_body_next` | `UV02R.x_body_next_Q` |
| PH-06 | L1 | `UHist1F.crosses_x` | `UV02R.crossesX_Q` |
| PH-08 | L1 | `XOneH1Hist.x_starts_inside`、`UHist1F.starts_inside_x` | `UV02R.x_starts_inside_Q`、`UV02R.startsX_Q` |
| PH-10 | L1 | `XOneH1Hist.x_field_split` | `UV02R.x_field_split_Q` |
| PH-19 | L1 | `XOneH1Hist.x_early_cut` | `UV02R.x_early_cut_Q` |
| PH-20 | L1 | `UHist1.early_end` | `UV02R.early_end_Q` |
| PH-23 | L1 | `XOneH1Hist.x_ph23` | `UV02R.x_ph23_Q` |
| PH-24 | L1 | `XOneH1Hist.x_role_split` | `UV02R.x_role_split_Q` |
| PH-32 | L1 | `UHist2.facts32_viol` | `UV02R.facts32_Q` |
| PH-33 | L1 | `UHist1F.starts_inside_x` | `UV02R.startsX_Q` |
| PH-39 | L1 | `XOneH1Hist.x_ph39_next` | `UV02R.x_ph39_next_Q` |
| PH-40 | L2 | `XOneH1Hist.x_cross_record`（响应方向边界） | `UV02R.x_cross_record_Q` |
| PH-03 | L2 | `UHist1.other_end` | `UV02R.other_end_Q` |
| PH-02 | L3 | `UMech.m02`；忠实重建 `UFaith2.f02_viol` | `UV02R.m02_Q`、`UV02R.f02_Q` |
| PH-21 | L3 | `UMech.m21`；`UFaith2.f21_viol`、`UFaith2.f21_two` | `UV02R.m21_Q`、`UV02R.f21_Q`、`UV02R.f21two_Q` |
| PH-25 | L3 | `UMech.m25_diff`（HCC-X1 视图） | 不变：v0.2 不改变 `XOne.obs` 上的视图冲突 |
| PH-26 | L3 | `UMech.m26_diff`（HCC-X1 视图） | 不变：同上 |
| PH-28 | L3 | `UMech.m28`；`UFaith2.f28_reparse` | `UV02R.m28_Q`、`UV02R.f28_Q` |
| PH-29 | L3 | `UFaith.f29_two`（忠实重建） | `UV02R.f29_Q` |
| PH-30 | L3 | `UFaith.f30_two`（忠实重建） | `UV02R.f30_Q` |

另有 `UV02R.x_target_split_Q`、`UV02R.x_method_split_Q`、`UV02R.x_component_Q`、`UV02R.late_end_Q`、`UV02R.rest_as_new_Q`，覆盖 `XOneH1Hist` 与 `UHist1` 中其余的违反谓词。

**结论：** 21 项在 v0.2 下全部保持违反，前提不变（用户已批准）。

**限制（F284）：** 这里的“v0.2”是当前的分层整合候选。一跳判定已整合 V-C8、V-C2（`UV02.QConflict`），但两跳判定 `UV02.QTViol` 仍建在 `XTwoHF.J21 = jd x1p h1p p1 v1of` 上，其中 B 跳的单跳接口是旧的 `XTwo.h1p`（v0.1 的 `HConflict`、`HComplete`），响应转换仍是 `XTwo.fwd1`。所以两跳层目前只整合了 V-C9、V-C6。“21 项在完整嵌入新版单跳语义和 V-C4 响应转换的最终两跳判定器下保持违反”仍为 OPEN，须在 v0.2 冻结前解决（F285、F286）。这 21 项从此作为 HCC-X 与 SD-TR 共同的历史回归基线，后续修改以保持它们为硬性要求。唯一的变化在 PH-29、PH-30 的 SD-II-U 机制观察 `UMech.t29`、`UMech.t30`：它们转发到 B 跳上不存在的交换，V-C9 判为记录无效（`UV02R.m29_ill`、`UV02R.m30_ill`，冲突诊断保留）。这两项的违反按用户对 F278 的裁决，由忠实重建承担。

## 七、RS-III 移交（PR #877，尚未合入，仅登记）

- **RS-P5：** 同一条可达执行，有两组八位组一致、行为都被 HF 允许的历史，一组判 Safe，一组判 Gap（`RSTwoWays.two_ways`）。两者的区别只在代理答复 417 时，历史登记的是请求已读完还是只看到请求头。抽取规则需要按实现自己的读取结果，登记答复时请求是否已读完；加上这一条后裁决唯一（`RSFaithful.verdict_stable`）。`told_whole` 的两组历史列为回归用例。这与 V-C1 和 HF-X 的 `HFXHeadAt` 区间事实同类。
- **RS-P6（用户已接受为投影缺口，交 SD-II；`UHfx.written_stage` 已获批准）：** 上游请求按意图登记为已送出，不区分全部写出、写出一部分和连接没有打开；后两种裁决总是 Gap，保守但无法了结。`UHfx` 的投影与 HF-X 的阶段直接衔接：写方记录上的请求是客户端开始的请求（`HFXOctets.Generated`），它的阶段为 Ended 当且仅当每个八位组都已写出（`UHfx.written_stage`，即 `HFXOctets.WrittenWhole`）；只写出一部分或完全没写出的请求是 Going（客户端看到连接结束后为 Aborted），不会是 Ended。两跳投影中，上游请求只能在已打开的连接上开始（`HFXProxy.PSend` 要求连接存在）。
- **RS-P5（用户已接受，纳入统一投影要求）：** 登记答复时请求是否已读完，按实现自己的读取结果；`UHfx` 中服务器的读取取自它实际的 `XsTake`，请求头读取的区间来自 `HFXHeadAt`。

## 八、SD-II-VI-3：目标身份、响应转换、信息性响应、部分消息

### O-RT-2 目标身份（V-C10，`theories/UTarget.v`）

RT 的 `RTRightEx.two_slashes_gap`：请求 `OPTIONS //x` 在正确且完整的执行中判 Gap，原因是它的目标类别为 `TUnsupported`，尽管模型已经做出了目标身份（路径 `//x`）。根源在 `SNTarget.supported`：它在 `HFUri.parse_ref t` 上判断请求是否针对整个服务器，即把目标当作一般 URI 引用来读，而 `//x` 这样读是权威部分为 `x`、路径为空的网络路径引用。按 RFC 9112 §3.2.1，origin-form 就是绝对路径，`//x` 是路径；针对整个服务器的请求是 asterisk-form，或代理转发的空路径 absolute-form（§3.2.4），origin-form 从来不是。

候选 V-C10（`UTarget.supported2`、`UTarget.tclass2`）只对 absolute-form 做整服务器判断，其余不变。HCC-X v0.1 与 `SNTarget` 不改。

| 定理 | 结论 |
| --- | --- |
| `UTarget.tclass2_change` | 两种分类只在 origin-form、OPTIONS、`parse_ref` 读出空路径且无查询时不同，此时旧分类为 `TUnsupported` |
| `UTarget.tclass2_ident` | 新分类为 `TIdent` 时，要么旧分类也是，要么是上面这一种情况且模型做出了身份：V-C10 不接受模型没有做出的目标身份 |
| `UTarget.slashes` | RT 的请求：旧分类 `TUnsupported`，新分类 `TIdent` |
| `UTarget.cases_kept` | `SNTarget.tclass_cases` 的其余情形（`*`、`http://a`、CONNECT、`/x`）类别不变；`GET //x` 仍为 `TIdent` |

**用户裁决：批准纳入 v0.2。** 后续要求（F290、F291）：证明新身份的 authority 为 Host 给出的 `a`、path 为 `//x`，且不会与其他资源的身份合并；接入 RT 的 `two_slashes_gap`，证明该正确执行由 Gap 变为 Safe；核查 H2、H3 的目标身份缺口。

这是完整性方向的放宽，不涉及冲突判定。尚未完成：把 `tclass2` 代入 RT 的观察，证明 `two_slashes` 在 V-C10 下判 Safe；以及 REF 的 HTTP/2、HTTP/3 来源（`RSH2.h2_wide_gap`、`RSH3.h3_wide_gap`），需要先确认它们是否属于同一原因。

### O-RT-1 响应转换（V-C4，`theories/UConvR.v`）

HCC-X v0.1 的转换关系 `XTwo.fwd1` 要求保留所有端到端字段，端到端由 `SNField.e2e` 判定，用的是请求侧的重建字段表 `HFProxy.remade_req`。响应方向沿用同一关系，所以代理按 RFC 9110 §11.7.3 删除 `Proxy-Authentication-Info` 也破坏转换（`RTConv.auth_info_dropped`，RT-F08 已改为合法字段值）。

候选 V-C4（`UConvR.e2e_r`、`UConvR.fwd1r`）在响应方向改用响应侧的表 `HFProxy.remade_resp`，请求方向不变。

| 定理 | 结论 |
| --- | --- |
| `UConvR.e2e_differ` | 两种端到端判定只在两张表之一列出该字段名时不同 |
| `UConvR.auth_info_r` | RT 的响应删除该字段后，在 `fwd1r` 下是合法转换，在 `fwd1` 下不是 |

尚未完成：以 `fwd1r` 构造两跳判定器，并重跑 `UMech.m28` 等依赖转换的回归。

**用户裁决（复审 `b10ea88c`）：方向批准，整合前须补约束。** 列入 `remade_resp` 的字段在 `fwd1r` 中不再受保持关系约束，但“允许重建”不等于“允许任意修改”。`HFProxy.FwdResp` 对这些字段另有约束（Date：`fr_date`、`fr_date_made`、`fr_dated`；代理认证字段：`fr_proxy_auth`；Via：`fr_via`；Content-Length：`fr_length`、`fr_framed`），`fwd1r` 没有包含它们：例如只有 Date 被无依据改写的响应，`fwd1r` 不会发现差异。V-C4 正式应用前，须把字段分为必须保持（比较有效语义）、允许删除（有独立协议或代理操作依据）、允许重建（检查适用的重建约束）、不属于当前安全性质（登记排除理由）四类（F292、F293）。不要求复制 `FwdResp` 的全部合规要求，只确定哪些转换差异具有独立的通信错误意义。在此之前 V-C4 只是登记的候选。

### V-12 信息性响应（仅登记）

用户的方向：同一个键上，前若干行是 1xx，最后恰好一行终局响应，1xx 不出现在终局之后；同一跳两侧对 1xx 的边界与归属必须一致，语义内容不要求一致。现有 HCC-X 的 `ExtraFinal` 已限制终局响应只有一个；1xx 的边界与归属由 `Boundary` 与读写配对覆盖。是否需要新增条款（1xx 出现在终局之后），要先有带 1xx 的执行见证，再交用户裁决。main 上已有的材料：

- IV-X-D3-A（`implementations/lifecycle/HccInterim.v`）：HAProxy 与 nginx 函数模型的联合执行，带 `100 Continue`。`HccInterim.interim_observed` 给出一次执行的观察，在 HCC v1 中良构、一致，目标身份齐全时为 Safe（`HccInterim.interim_verdict`）。这是 HCC v1 的观察（同键上 100 与终局响应并存），可经 `XOneH1Hist.alpha_e` 转到 HCC-X 的一跳观察；转换后在 v0.1 与 v0.2 下的裁决尚未证明。该目录依赖 HAProxy 模型库，不在 `theories` 的构建中，需要确认能否在本线引用。
- RS-II 的 RS16：REF 封闭系统中没有中间响应（`RSStatus.single_answers`）；对端为任意 HF 机器时，最终响应之前可以有中间响应，三种处置结局仍成立（`RSFate.joint_kept`）。这是对任意执行的结构性结论，没有给出一条具体的带 1xx 的执行，也没有整链判据，不能直接作 V-12 的见证。
- HF-X：`XsEarly` 可以生成 1xx 而不关闭连接（`HFXRun.SOccurs` 中 `interim` 一支），`UHfx.hx` 可以把这样的运行投影为一跳观察；目前 HF-X 的示例运行里没有带 1xx 的。

### 部分消息：V-14、O-RT-3、RS-P4（仅登记）

V-14 已定：被拒绝并已答复的消息登记为“读到过一条请求、内容未知”，同一执行判 Gap（`RSEx.cut_head_apart` 为永久回归）。O-RT-3 的反面对照 `RTCutEx.half_forgotten`（省略已开始的请求并标为完整，得到 Safe）说明不能靠删记录了结。可用的执行事实：HF-X 的 `HFXHeadAt.headed_span` 给出任何读过请求头的请求的区间，`UHfx` 的投影据此可以把部分读取登记在 `bp` 上，而不是省略。具体条款待 HF-X-V 合入后，与 V-C1 一起提交。

SD-TR（PR #879，尚未评审）的相关结果，供设计参考：HCC-X 的执行观察分不出 `half_right` 与 `half_wrong` 两次可达执行（`TRHcc.no_reading`），后者已把别人回答的开头交给了客户端；登记每个已经开始的回答的来源，就能把两者区分开（`TRHcc.begun_decides`）。这说明部分消息的登记不只是请求方向的部分读取：响应方向已开始交付的回答，也需要登记它的来源。

## 九、下一轮整合的强制项（用户 08:44、08:46 裁决）

**F285–F288（#872 评审）：** F285 构造能承载 v0.2 单跳语义的两跳判定接口；F286 整合 V-C4 响应转换并保持请求转换回归；F287 PH-29 原观察的冲突诊断保持证明，与 PH-30 对齐；F288 把冻结的 21 项登记为持续检查，写明每项使用的观察与定理。

**V-16 部分响应的来源与提交（SD-TR，PR #879，强制验收）。** HCC-X 的观察分不出 `half_right` 与 `half_wrong`（`TRHcc.no_reading`）：只要保留当前观察结构，任何判定函数都无法区分。新观察须对每条已开始对外交付的响应表达：所属客户端事务；实际使用的上游响应实例，或有依据的自产、替换；首次不可撤销的交付事件；已交付范围；是否完整结束；后续中止或终止的依据。归属检查不得以完整写出为前提：首次不可撤销的错误交付发生时就要识别；尚未对外产生作用、后被撤销的内部选择不单独判 Viol。强制回归：`half_right`（终止证据充分）Safe；`half_wrong`、`begun_wrong`、已错误交付后重置全部流均为 Viol；正确选择后尚未完成仍有义务为 Gap；隐藏关键来源后的共同观察为 Gap；`cancel_half`、`cancel_reading`、已合法放弃的 `cancel_unsent`、证据充分的 `closed_untaken` 为 Safe（后四项限于没有其他冲突且终止事实充分的对应执行）。一般定理：同一适用域内 HCCX.Safe(O(E)) 推出 OK(E) 且 Settled(E)；响应归属子域内 Misdelivered(E) 推出关联冲突。

**V-17 在途事务的生命周期覆盖。** `TRSettle.settled_iff`：Settled 等价于 Over 加 Arrived。完成性审查必须覆盖客户端已发起、尚未到达代理的事务：谁开始了事务、是否已到达下一参与方、未到达的事务是否有可靠的终止依据。不能直接把 `RTOver.Over` 当作最终的完成性定义。`UHfx2` 中下游请求的“开始”（`HFXInst.begun`）与“到达”（`HFXOctets.ArrivedWhole`）都是执行事实，可以作为接口。

部分响应来源的接口确定后，直接告诉 SD-TR 线程（TR13 起使用）。

## 十、F285–F287：新版两跳判定器（`theories/UV02T.v`）

`UV02.QTViol` 建在 `XTwoHF.J21` 上，第二跳仍按 v0.1 的 `h1p` 判定，响应仍用 `fwd1` 转换（F284）。`UV02T` 换上 v0.2 的接口：

- `h1q`：第二跳协议，冲突为 `UV02.QConflict`（V-C8、V-C2），完整性为 `UV02.QComplete []`（V-C8、V-C1）；
- `jdq`：请求仍用 `fwd1`、`fwd1x`，响应改用 `UConvR.fwd1r`（V-C4）；`J21q := jdq x1p h1q p1 v1of`；
- 判定 `TSafeQ`、`TViolQ`、`TGapQ`、`TIllQ`（V-C9、V-C6 的两跳层），互斥（`tverdicts_q`）。

结果：

- 记录有效性与判定器无关：`twfv_q`（`J21` 与 `J21q` 的 V-C9 有效性相同）。
- 第二跳上 v0.1 的冲突，只要 V-C8 的 408 不能解释，在 `J21q` 下仍是冲突（`hop_b_q`）。
- 两跳回归全部保持违反（F285、F286）：`f30_T`、`f29_T`、`f21two_T`、`m21_T` 经第二跳冲突；`f28_T`、`m28_T` 经请求转换冲突，请求方向未变。
- PH-29、PH-30 的机制观察仍判记录无效（`m29_ill_T`、`m30_ill_T`），而冲突诊断在 `J21q` 下保持（`m30_conf_T`；F287：`m29_conf_T`，与 PH-30 对齐）。

13 条定理的 Print Assumptions 均为闭合。限制：V-C4 的字段划分（F292、F293）尚未做，`J21q` 的响应方向因此仍是登记候选；本文件只证明换上新接口后历史违反不丢失，不涉及新接口下的 Safe 增量。F288 见第十一节。

## 十一、F288：21 项历史违反登记为持续检查

登记表 `evidence/sd-ii-vi/baseline21.json` 逐项写明使用的观察、v0.1 依据、v0.2 一跳回归（`UV02.QViol` 或 `UV02.QTViol`），以及新版两跳判定器 `UV02T.J21q` 下的回归。`scripts/check-baseline21.py` 随 PR 检查运行（`scripts/pr-check.py`），检查：恰好 21 个不同单元；每项都有观察、v0.1 依据，以及 v0.2 定理或不变的理由；所列定理都在对应模块中定义；证明文件 `UV02R.v`、`UV02T.v` 中没有 Admitted、admit 或公理；每项单元与定理都写进本报告。定理本身由 Rocq 编译检查，所以删掉或改坏其中任何一条，CI 都会失败。

| 单元 | 层级 | v0.2 一跳回归 | `J21q` 两跳回归 |
| --- | --- | --- | --- |
| PH-01 | L1 | `UV02R.x_ph01_Q` | — |
| PH-05 | L1 | `UV02R.x_body_next_Q` | — |
| PH-06 | L1 | `UV02R.crossesX_Q` | — |
| PH-08 | L1 | `UV02R.x_starts_inside_Q`、`UV02R.startsX_Q` | — |
| PH-10 | L1 | `UV02R.x_field_split_Q` | — |
| PH-19 | L1 | `UV02R.x_early_cut_Q` | — |
| PH-20 | L1 | `UV02R.early_end_Q` | — |
| PH-23 | L1 | `UV02R.x_ph23_Q` | — |
| PH-24 | L1 | `UV02R.x_role_split_Q` | — |
| PH-32 | L1 | `UV02R.facts32_Q` | — |
| PH-33 | L1 | `UV02R.startsX_Q` | — |
| PH-39 | L1 | `UV02R.x_ph39_next_Q` | — |
| PH-40 | L2 | `UV02R.x_cross_record_Q` | — |
| PH-03 | L2 | `UV02R.other_end_Q` | — |
| PH-02 | L3 | `UV02R.m02_Q`、`UV02R.f02_Q` | — |
| PH-21 | L3 | `UV02R.m21_Q`、`UV02R.f21_Q`、`UV02R.f21two_Q` | `UV02T.m21_T`、`UV02T.f21two_T` |
| PH-25 | L3 | 不变（v0.2 不改变 XOne.obs 上的视图冲突） | — |
| PH-26 | L3 | 不变（v0.2 不改变 XOne.obs 上的视图冲突） | — |
| PH-28 | L3 | `UV02R.m28_Q`、`UV02R.f28_Q` | `UV02T.m28_T`、`UV02T.f28_T` |
| PH-29 | L3 | `UV02R.f29_Q`、`UV02R.m29_ill` | `UV02T.f29_T`、`UV02T.m29_ill_T`、`UV02T.m29_conf_T` |
| PH-30 | L3 | `UV02R.f30_Q`、`UV02R.m30_ill` | `UV02T.f30_T`、`UV02T.m30_ill_T`、`UV02T.m30_conf_T` |

PH-29、PH-30 的机制观察在两种两跳判定器下都判记录无效，冲突诊断保留；违反由忠实重建承担（F278）。

## 十二、F260：HS 的 HEAD 执行在候选下的判定（`theories/UHead.v`）

HS 的 `HSXHead.head_run` 是一条真实 HTTP/1.1 执行：服务器超时，按自己的字段（`Content-Length: 0`）写出连接级 408；客户端在等一个 HEAD，按 RFC 9112 6.3 第 1 项以 `NoBody` 读同样的字节。冻结的 v0.1 上 408 条款不适用，判 Viol（`HSXHead.head_viol`）。HS 把候选判定留给 SD-II，这里在 HS 自己的观察 `head_xf` 上证明：

- `UHead.head_res408C`：V-C8 的 `UViewC.Res408C` 在该执行上成立，两侧视图只在边界读法上不同（`HSXHead.head_agree_but_bnd`）；
- `UHead.head_noconflict`、`UHead.head_consistentC`：去掉被解释的读取后观察一致，所以没有 `UViewC.HConflictC`；
- `UHead.head_completeC`：两条请求的目标都确定（`HSOne.TargetDet`，HS 的 GET 执行同样带这个前提，这里对 HEAD 请求也要）时完整；
- `UHead.head_f260`：v0.1 判 Viol，V-C8 判 Safe，整合候选 `UV02.QSafe []` 判 Safe；`UHead.after_f260`：HS516 的 GET 执行三者都判 Safe。两条执行只差待答请求的方法，判定的差别只来自 V-C8。

证明沿用 HS 对 GET 执行的证明（HS620 到 HS623），把 `Res408` 换成 `Res408C`。8 条定理的 Print Assumptions 均闭合。观察仍是 HS 在执行终态上手工装配的观察（“可达执行及其手工装配观察”，HS-F260），不是统一投影。

## 十三、V-C1 接上 HF-X 的执行事实（`theories/UHfxHead.v`）

HF-X-V（#876）合入后，`HFXHeadAt.given_up_span` 给出服务器读过请求头而后放弃的请求，其请求头在服务器输入中所占的原始字节段，起点是服务器停下的位置。`UHfxHead.hxp t p` 是 `UHfx.hx t` 再加上这段部分读取。`UHfxHead.given_up_abandoned`：HF-X 的 `GivenUp`，加上该请求是客户端最后开始的请求、服务器为它写出且客户端读到了最终响应（状态 200 及以上），推出投影上 V-C1 的合法放弃（`UClose.Abandoned`），部分读取就在 HF-X 给出的区间上。记录的每一部分都来自执行，Print Assumptions 闭合。

## 十四、固定参考案例 REF-T3（用户 09:14 裁决）

REF-T3：此前的证明同时满足“被复位的请求有合法依据”与“CONNECT 得到 4xx”，却仍允许格式错误的 CONNECT 被当作普通 CONNECT 处理；缺的是反方向的义务（回答了的 CONNECT 必须合法）。也就是说，全部登记入口都已证明时，合规谓词仍可能少一个方向。用户把它定为 HF、HS、SD-II 后续评审的固定参考案例。SD-II 检查 v0.2 定义是否充分时逐项对照：每个判定条款除了“冲突推出错误”（`UErr` 方向）和“Safe 推出 OK 且 Settled”（V-16 的一般定理）之外，还要问反方向是否也有义务，例如 V-C4 的“允许重建”是否同时要求重建结果满足重建约束（F292、F293），V-C1、V-C7 的“合法放弃”是否同时要求放弃有执行依据（已由 `UHfxHead.given_up_abandoned`、`UHfx.unconsumed_proj` 从执行事实推出）。不改变 F290 至 F295 的顺序。

## 十五、V-16 第一步：已开始交付的响应表（`theories/UBegun.v`）

在 RT-III 的执行（`RTAbort.cut`）上，按 `(t, u, x)` 和候选流列表 `ids` 给出表 `UBegun.begun_table`。“开始”按网关在该流上已写出的内容判定（`RTAbort.g_said` 非空），不按流是否有答案槽（SD-TR 的要求）。每行：流号；来源 `UBegun.bsrc`（`BRelay n o` 转发上游第 n 个响应、来源实例 o；`BOwn` 网关自产；`BReplace n o` 替换第 n 个上游响应；`BFail` 连接关闭时网关的答复；`BNone` 没有记录的决定）；已交付的内容；交付是否结束（`UBegun.row_ended`：就是已交付内容本身是否结束，不是请求是否读完）；网关侧是否已重置。

- `UBegun.begun_iff`、`UBegun.begun_once`：每条已开始的流恰有一行；
- `UBegun.row_said`：行中的交付内容就是网关自己的写出记录；
- `UBegun.begun_answered`：正确网关的每一时刻（`RTAbort.Held`），已开始的流都有答案，交付内容遵循该答案；
- `UBegun.src_relay`、`UBegun.src_local`：来源与 RT-III 的 `source_cut` 一致。

7 条定理闭合。按 desk 实例化时，`ids` 固定为全部已开始的流（SD-TR 的 `TRRun.said_streams`，`TRRun.said_in` 证明不漏），观察函数以 desk 为参数，外包现有的 `(t, u, x)` 函数。尚未做：首次不可撤销交付事件与归属检查（`half_right`、`half_wrong`、`begun_wrong` 的回归需要 SD-TR 的 #879）。SD-TR 已证明（`TRV02.short_of_evidence`，尚未开 PR）只加这张表不够：`cancel_half` 与放弃后的 `cancel_unsent` 各有一条未了结的执行与它观察完全相同。新观察还须由执行给出：客户端开始的每条流是否已到达代理并在代理侧结束（V-17）；代理放弃的请求列表（desk 的 `k_left`，不在 `(t, u, x)` 中，所以观察函数要多一个参数或直接以 desk 为参数）。在此之前这两项不放宽为 Safe。

## 十六、F290：V-C10 接受的身份是正确的身份（`theories/UTargetId.v`）

- `UTargetId.origin_ident`：任何 origin-form 目标的身份，都是 Host 给出的 authority 加上目标自己的路径和查询，不经过通用 URI 引用的解读；
- `UTargetId.slashes_ident`：RT 的 `OPTIONS //x`（`Host: a`）的身份是 http、主机 `a`、端口 80，路径 `//x`，无查询；`UTargetId.slashes_class`：分类由 `TUnsupported` 变为 `TIdent`，就是这个身份；
- `UTargetId.slashes_apart`：它与 `/x`、`/`、按网络路径解读得到的 `http://x/`、整服务器的 `OPTIONS *` 的身份都不同，`//x` 与 `//y` 也不同，没有把不同资源合并。

4 条定理闭合。F291（接入 RT 的 `two_slashes_gap`）的情况：RT 的第一跳观察用 `XOneView.vfull1`，它要求 `RCore5.tview_of` 给出的分类为 `TIdent`，这个分类由 `SNTarget.tclass_of` 算出，属于冻结的 v0.1。V-C10 接入 RT 需要一个候选第一跳协议，用 `UTarget.tclass2` 重算请求视图的分类，再在 `RTRight.right_safe` 的证明中替换 `known_targets` 前提（它只在 `RTRight.job_full` 中用到）。下一步做这个候选协议与 `two_slashes` 的 Safe 证明。

## 十七、F292、F293：响应重建字段的分类与对照（`theories/UConvR2.v`）

按用户的四类划分 `HFProxy.remade_resp` 的六个字段。判断标准：转换差异是否有独立的通信错误意义，即接收方会不会因为这个差异，对同一条消息得出不同的语义。

| 字段 | 类别 | 依据与判定 |
| --- | --- | --- |
| Date | 允许重建，检查重建约束 | RFC 9110 §6.6.1；`HFProxy.fr_date`、`fr_date_made`。原有的有效 Date 必须保持；否则可以保持、删除，或换成代理自己的值。Date 参与缓存新鲜度的计算（RFC 9111 §4.2.3），无依据的改写会改变语义。`UConvR2.DateOk` |
| Proxy-Authenticate | 允许删除或重建，检查重建约束 | RFC 9110 §11.7.1；`HFProxy.fr_proxy_auth`（`HopAuth`）。可以删除、保持，或换成代理自己的值；换成其他值会让客户端回答错误的认证质询。`UConvR2.AuthOk` |
| Proxy-Authentication-Info | 允许删除或重建，检查重建约束 | RFC 9110 §11.7.3；同上 |
| Content-Length | 允许重建，检查重建约束 | RFC 9110 §8.6；`HFProxy.fr_length`、`fr_framed`。可以保持、删除，有内容时可以重算为转发后内容的长度，或者是代理声明的长度。`UConvR2.CLOk` |
| Via | 不属于当前安全性质（登记理由） | RFC 9110 §7.6.3 允许编辑与合并成员；Via 不改变客户端或源站对消息的解释。循环检测是另一项性质，不在 HCC-X 中 |
| Connection | 不属于当前转换性质（登记理由） | 逐跳字段；连接是否关闭由每一跳的 `h1cl` 与单跳判定检查 |

**用户已批准备选甲（09:50 评审 #880）：** Content-Length、Date、Proxy-Authenticate、Proxy-Authentication-Info 纳入跨跳转换检查；Via 排除（当前研究范围不含代理路径与循环检测，Via 的协议义务仍属 HF 合规性研究）；Connection 排除跨跳比较（逐跳语义，由各跳分别验证）。用户同时指出 `CLOk` 还不能直接作为最终冲突判据：须取得请求方法与响应状态（F296），区分转换正确、冲突与证据不足（F297，缺声明应为 Gap 而不是 Viol），声明须绑定到独立的生成或转换事实（F298）。 原划分把 Content-Length 登记为“不属于当前转换性质”，理由是有内容时内容由 `vc` 比较（`UConvR.fwd1r` 的 `agree eq (vc a) (vc b)`），HTTP/1.1 一跳上长度决定读方边界（`XOneH1B.hv` 的 `h1bd`，由 `XOneH1B.hok` 比较，读错长度即 `XOneH1B.Boundary` 冲突）。这个理由有两种情况覆盖不到：（1）HEAD 与 304：两侧边界都是 `NoBody`，内容为空，`vc` 与 `h1bd` 都比较不到长度值，而 Content-Length 在这里说的是对应 GET 的表示长度（RFC 9110 §8.6）；（2）下游一跳是 HTTP/2 或 HTTP/3（`XOneView.view1`）时，长度不决定边界，`vok1` 不检查 Content-Length 与内容是否一致（RFC 9113 §8.1.1 规定这样的消息格式错误）。所以改为在转换中检查。原划分列为备选；另一备选是 Via 也检查，按 `HFProxy.ViaOk` 的形式。

**CLOk 的两处限制。**（1）变换内容的代理：RFC 9110 §8.6 允许对 HEAD 给出 GET 响应本应发送的长度，对 304 给出 200 响应本应发送的长度；代理按 §7.7 变换了表示时，这就是变换后的长度，是合规的。HF 的 `HFProxy.fr_length` 只允许删除或保持，比 RFC 严。`CLOk` 在没有内容时只接受保持、删除或声明的长度（`UConvR2.len_bodiless`：未声明时拒绝，声明了就接受），所以变换内容的代理必须声明它给出的长度，否则会被误判为转换冲突。这是放宽条件：声明须由执行给出。（2）视图里没有请求方法，HEAD 的响应与内容为空的普通响应分不开：对后者，代理新加的 `Content-Length: 0`（例如上游用分块编码发了空内容）同样需要声明，否则误判。对照：`UConvR2.len_remade`（重算为转发后内容的长度，接受）、`UConvR2.len_wrong`（不是内容长度又没有声明，拒绝）。

**观察的缺口：** 观察里没有代理自己生成了什么，所以“换成代理自己的值”与“任意改写”分不开。`UConvR2.decl` 把代理自己的值作为声明交给判定（Date 的生成值、认证字段的生成值、无内容时给出的长度）；没有声明时（`UConvR2.nodecl`），只接受“保持”和“删除”。这与 REF-T3 的教训一致：“允许重建”还须有反方向的义务，即重建的结果有依据。声明应当由执行给出（HF-X 或 RT 的代理状态），不能由观察构造者自填，这是后续接入项。

`UConvR2.fwd1rc d` 是 `UConvR.fwd1r` 加上上述三类检查（`UConvR2.fwd1rc_r`：只多检查，不多接受）。对照（F293）：

- 合法删除：`UConvR2.drop_ok`，RT 的响应删掉 Proxy-Authentication-Info，在 `fwd1rc nodecl` 下转换成立，在 `fwd1` 下不成立；
- 合法重建：`UConvR2.date_added`，原本没有 Date，代理加上声明过的 Date，转换成立；未声明时不成立；
- 不应接受的语义变化：`UConvR2.date_changed`，有效的 Date 被改写，在任何声明下都不成立；而 `fwd1r` 根本不看 Date（`UConvR2.date_unseen`）。

8 条定理闭合。字段分类已获批准；`fwd1rc` 仍是候选，按 F296 至 F299 修正后接入。

## 十八、V-16、V-17：以 desk 为参数的观察（`theories/UObsD.v`）

按 SD-TR 的要求，下一轮观察以 `RTSettled.desk` 为参数，外包现有的 `(t, u, x)` 函数。`UObsD.obsD_of s` 有四部分，全部由执行的 desk 算出，不含任何声明：

- `od_cut`：RT-III 的 `observed_cut`；
- `od_begun`：V-16 的已开始交付响应表，流列表固定为 `TRRun.said_streams`，不漏行（`UObsD.begunD_all`，用 `TRRun.said_in`）；
- `od_started`：V-17，客户端开始的每条流在客户端是否结束、是否已到达网关、在网关是否结束（`UObsD.srow`）；
- `od_left`：网关放弃的请求（`k_left`，`UObsD.left_exact`）；
- `od_decided`：客户端开始、网关已决定答复的流（`RTAbort.answer_of`，`UObsD.decided_iff`），按 SD-TR 的要求加入：否则“网关决定自己作答、一个单元都没写就被重置”的已了结执行看不出已作出决定。

结果：`UObsD.startedD_settled`，所有行的三个标志都为真，当且仅当 `TRSettle.Settled` 的 `st_client`、`st_arrived` 成立，且客户端开始的每条流在网关都已结束；`UObsD.settled_flags`，`Settled` 推出所有标志为真（`st_gate` 本身还覆盖网关看到、客户端未开始的流，这些不在行中）；`UObsD.arrived_rows`，到达标志就是 `TRSettle.Arrived`。SD-TR 的 `cancel_half` 与 `cancel_unsent` 两对执行（`TRV02.short_of_evidence`）有相同的 `observed_cut`，由 `od_started` 与 `od_left` 区分。判定名（供 SD-TR 的 TR13 到 TR16 使用）：`UObsD.DSafe`（`UV02T.TSafeQ` 加上 `UObsD.DSettledObs`，即所有开始的流在两端结束且已到达）、`UObsD.DViol`、`UObsD.DGap`、`UObsD.DIll`，互斥（`UObsD.dverdicts`）；`UObsD.dsafe_settled`：DSafe 推出旧两跳 Safe 和 V-17 的两条事实。V-16 的归属检查还没有进 `DViol`，要等 SD-TR 的错配谓词。8 条定理闭合。

## 十九、后续义务：HCC-X 比 SD-TR 多要求的两项（用户 09:39，RS-IV 评审第四节）

RS-IV 的 `hcc_exactly`：HCCSafe 当且仅当 Done、AllRead 与 OriginsRead 都成立（后两项含目标身份要求）；在 `Patient` 域内 TRSafe 当且仅当 Done。所以 HCCSafe 推出 TRSafe，反之不成立（417 只登记请求头、502 源站完全未读时，HCC-X 判 Gap，SD-TR 判 Safe）。用户的判断：SD-TR 在响应归属这一维度上更精确，但不能据此认定它整体上更好。HCC-X 额外要求的**请求完整性**（源站读完请求）和**目标身份**，后续要分别论证是否必要：各自找一个违反该义务、而响应归属正确的执行，说明它是否构成独立的通信错误（参照 REF-T3：检查是否缺了反方向的义务），否则登记为过严并给出放宽候选。登记为 SD-II 后续义务，不改变现有优先级。

**SD-TR 提议的下一步判定（候选，登记，未应用）：** 归属冲突 `DMis`（`od_begun` 中有转发行，其流与上游响应的配对不在 `fq` 中），`DViol` 改为有效且（`TConflictV` 或 `DMis`）；了结 `DDone` 四条（`DSettledObs`；上游连接已关闭或请求都有响应；每个已读请求已转发、已放弃或已决定；每个已读最终响应都有处置）；`DSafe` 改为有效、无冲突、无 `DMis`、`DDone`，不再要求完整的 `TCompleteR`，否则 `cancel_half`、`cancel_unsent`、`cancel_reading`、`closed_untaken` 都停在 Gap，与 V-16 的强制回归不符。SD-TR 预计可证 `DDone` 与 `Settled` 等价，证明由 SD-TR 写。这改的是完整性层，不放宽冲突判定；是否保留目标身份等其他义务，按第十九节分别论证。

## 二十、合入前的三项限制（用户 09:50 评审 #880）

1. **F288 的检查能力。** `scripts/check-baseline21.py` 用正则表达式检查定理名字存在、数量为 21、不重复、证明文件中没有 Admitted 或公理、报告提及定理。它不能保证“改坏任何一条都会失败”：定理保留原名而结论被削弱（例如改为 `True`），名字检查仍会通过；数量为 21 也不保证单元集合没有被替换。语义保护要靠冻结的 Rocq 回归模块，逐项写出预期的定理类型，并固定 21 项的编号集合与证据等级（F300）。
2. **`fwd1rc` 尚未接入。** 两跳判定器 `UV02T.J21q` 的响应转换仍是 `UConvR.fwd1r`：响应专用字段表已接入，Date、Content-Length 与认证字段的重建约束在 `UConvR2.fwd1rc` 中独立建模，但最终两跳判定尚未使用它们（F299）。
3. **V-C7 的空声明。** `UV02T.h1q` 的完整性是 `UV02.QComplete []`：第二跳使用空的未消费声明列表，V-C7 的完整能力还没有通过这个接口传进两跳判定器（F301）。（已由第二十六节 `UV02U` 处理。）

V-C8 已由用户正式批准纳入 v0.2（`UHead.head_f260`、`UHead.after_f260`），保留两项限制：观察仍由 HS 手工装配；尚无一般的自动忠实投影定理。

## 二十一、F303：接入 SD-TR 的归属证明（`theories/UObsD.v`、`theories/TRBegun.v`）

`UObsD.DMis`（V-16 的归属冲突）与 `UObsD.DDone`（观察可见的了结，四条）移入 `UObsD`，判定改为：`UObsD.DValid`（V-C9 有效性，在 `UV02T.J21q` 上）；`UObsD.DConf`（`J21q` 的两跳冲突或 `DMis`）；`UObsD.DSafe`（有效、无冲突、`DDone`）；`UObsD.DViol`；`UObsD.DGap`；`UObsD.DIll`，互斥（`UObsD.dverdicts`）。`DSafe` 用 `DDone` 代替 `UCand.TCompleteR`，只改完整性层，不放宽任何冲突；`DSafe` 不含目标身份义务，`Settled` 不需要它（是否保留见第十九节）。

SD-TR 的 `TRBegun`（TR13 至 TR16，证明由 SD-TR 写，引用上面的定义）：`TRBegun.mis_exactly`（首轮域内 ¬ok 当且仅当 `DMis`，不论回答是否写完、是否已重置）；`TRBegun.done_settled`（任意网关，`DDone` 推出 `Settled`）；`TRBegun.settled_done`（正确网关，反方向）；`TRBegun.new_right`、`TRBegun.new_exactly`；`TRBegun.regression`、`TRBegun.regression_more`（21 次执行：`half_right`、`cancel_half`、放弃后的 `cancel_unsent`、`cancel_reading`、`closed_untaken`、`crossed_unsent` 判 Safe 一侧；`half_wrong`、`begun_wrong` 判 Viol；`right_begun` 判 Gap）。

**SD-TR 的 `TRVerdict`（在 SD-TR-I 的共同域 `FDom` 上，网关对错都算，源站不提前答复）补上了这一缺口：** `TRVerdict.valid_any`（`DValid` 总成立，域内没有 `DIll`）；`same_start_none`（第二跳没有 `SameStartD`）；`TRVerdict.conflict_any`（在 `Plain_names` 下，`J21q` 的两跳冲突推出 `DMis`，即域内除归属错误外没有别的冲突）；`TRVerdict.dsafe_iff`、`TRVerdict.dviol_iff`、`TRVerdict.dgap_iff`（三个判定就是 `DMis` 与 `DDone` 的组合）；`TRVerdict.verdict_sound`（`DSafe` 对所有观察相同的执行可靠，不需要 `Plain_names`；`DViol` 的可靠需要它）；`TRVerdict.verdict_right`（正确网关：`DSafe` 当且仅当 `Settled`，且不会 `DViol`）；`TRVerdict.final_runs`（21 次执行按完整的 `DSafe`、`DViol`、`DGap` 判定）。`Plain_names` 是观察上的条件：两跳的响应都不带 Host、Max-Forwards、Proxy-Authorization，就是下面所说 `fwd1r` 过严的那一处，是否去掉在 F299 中决定。

**尚缺（用户 #880 评审第七节、SD-TR 的提醒）：** `TRBegun` 只证了归属与了结两部分。最终 `DSafe` 还要求 `DValid` 与无 `J21q` 两跳冲突。归约：`UObsD.valid_q`，RT-III 在 `J21` 上的有效且无冲突（`RTAbortObs.abort_consistent`）推出 `DValid`；`UObsD.noconf_q`，再加上第二跳没有 V-C2 的 `SameStartD`、响应转换在 `UConvR.fwd1r` 下没有冲突，就推出 `J21q` 下无冲突。这两条剩余义务由 `TRVerdict` 在共同域内证明（上文），只有响应转换一条需要 `Plain_names`。原因是在一般情形下不成立：RT 的网关从所有消息中删去 Host（`RefBridge.hop`），带 Host 的响应在 `fwd1` 下转换成立、在 `fwd1r` 下不成立（Host 在 `remade_req` 中、不在 `remade_resp` 中）。Host 在响应中没有意义（RFC 9110 §7.2 只为请求定义它），所以这是 `fwd1r` 过严，不是网关错误；F299 接入重建约束时一并处理。

## 二十二、F300：21 项持续检查改用冻结的定理类型（`theories/UBaseline21.v`）

按用户 #880 评审第五节：`UBaseline21` 为 21 项的每条 v0.2 一跳回归与 `J21q` 两跳回归各写一个 `Example`，完整写出预期类型（单元、观察对象、前提、判定），由回归定理本身证明，共 35 条。回归定理的结论被削弱、前提被改动，类型就对不上，构建失败。该文件冻结：它的 SHA-256 记在 `evidence/sd-ii-vi/baseline21.json` 的 `frozen_module` 中。`scripts/check-baseline21.py` 另外检查：21 项的编号集合与冻结的集合完全相同（不只是数量）；每项有证据等级（`general` 任意满足前提的观察、`concrete` 具体观察、`mechanism_and_faithful` 机制观察与忠实重建、`unchanged_view` 视图冲突不变）；每条 v0.2 与两跳回归定理都在冻结模块中有固定类型；冻结模块的散列没有变化。测试 11 条（`scripts/test_check_baseline21.py`），对每种破坏都确认报错。

## 二十三、F296 至 F298：带上下文、三值、以证据为据的 Content-Length 判定（`theories/UConvR3.v`）

按用户 #880 评审第三节，`UConvR2.CLOk` 不作为最终冲突判定，改为 `UConvR3.cl_judge`：

- F296：判定带上下文 `clctx`（请求方法取自本次交换的请求，以及响应状态码）。HEAD 与 304 响应的长度指 GET 或 200 响应本应有的长度（RFC 9110 8.6）；1xx、204 与 CONNECT 的 2xx 不得带此字段。
- F297：结果三值 `COK`、`CConflict`、`CUnknown`。只有 `CConflict` 算冲突；`CUnknown` 留作 Gap，不判违反。`cl_unknown_iff`：结果为 Unknown 恰当长度被改写、没有内容可对照（HEAD 或 304）、且没有执行证据。`cl_conflict_sound`：冲突只在写出的值与转发的内容长度或证据矛盾、或出现多个值时成立。
- F298：没有内容的响应改写长度，只有代理自己计算的证据（`clev.ev_len`）能支持；写出的值不能证明自己（`written_not_evidence`）。
- 在不得发送的位置出现此字段，是发送方违反自身义务，不是两跳之间的不一致，另行报告（`cl_noncompliant`）。
- 回归：重算的长度（`r_recomputed`）、写错的长度（`r_wrong_len`）、HEAD 改写无证据为 Unknown（`r_head_noev`）、有证据为 OK（`r_head_ev`）、证据矛盾为冲突（`r_head_badev`）、空内容补 0（`r_empty_get`）、204 带长度另行报告（`r_204`）。


## 二十四、F299：把 Content-Length 判定接入两跳判定（`theories/UObsC.v`）

`UV02T.J21q` 的响应转换 `UConvR.fwd1r` 不检查 Content-Length（它在 `HFProxy.remade_resp` 中）。`UObsC` 把 `UConvR3.cl_judge` 接到这一字段上：

- 上下文绑定到执行（`CLAt`）：代理在 A 跳写出的响应 `y`，由 B 跳读到的 `x` 转发而来；方法取 A 跳同一交换（`wk y`）的请求；状态取自 `y` 自己的视图。
- 证据是观察中的代理生成日志 `oc_len`（写实例、它计算的长度）。`EvBound`（F298）：每条日志都指向代理在 A 跳写出的一个响应，每个写实例至多一条。写出的值从不用作证据。
- `CConflict` 进入冲突（`CLConf`，属于 `CConf`）；`CUnknown` 是 Gap（`CLUnk`：`CSafe` 要求没有，`CGap` 在有它时成立）。

结果：`cverdicts`（互斥）；`csafe_dsafe`（`CSafe` 推出 `UObsD.DSafe`，不放松任何冲突）；`dviol_cviol`（`UObsD` 的违反仍是违反）；`unknown_gap`（只有 Unknown 时判 Gap，不判违反）；`cl_conflict_viol`；`kept_ok`（值不变时判 OK）。

尚未处理：日志的来源（代理确实计算了这个长度）是观察的前提，模型里没有代理的表示生成；`fwd1r` 对 Host、Max-Forwards、Proxy-Authorization 的处理（SD-TR 的 `Plain_names`）未改，留在 F299 的后续中决定。

## 二十五、RS-V 验收的两条方法结论并入 v0.2（`theories/UDomain.v`）

按用户 RS-V 总验收第二节与第七节，v0.2 直接采纳：

1. **安全裁决必须显式包含相容执行域。** `UDomain` 对执行集 `D`、观察映射 `obs` 与性质 `OK` 定义 `SafeIn D o`（`D` 中观察为 `o` 的执行都 OK，且至少一条）、`ViolIn`、`GapIn`（两种都有）、`IllIn`（一条都没有）。结果：`in_verdicts`（至多一种成立）；`narrow_safe`（缩小执行域后，只要仍有该观察的执行，Safe 与 Viol 保持不变）；`gap_undecidable`（域内有 Gap 观察时，观察上的任何谓词，可计算与否，都不能在该域上等价于 OK，即 RS 的 `blind_pair` 的抽象形式）；`decidable_no_gap`（反过来，若某个观察谓词在域上等价于 OK，则没有 Gap 观察）。全部不依赖公理。
   v0.2 的裁决（`UObsD.DSafe`、`UObsC.CSafe` 等）是对截面的判断，其执行域随之写明：截面等于给定截面、并由所述网关模型抽取出来的执行。以后每条 Safe、Viol、Gap 的结论都要注明执行域；同一观察在较窄的域上可能从 Gap 变为 Safe（RS 的 Patient 域），这不是放松冲突判定，而是换了陈述的域，必须单独登记。
2. **遇到 Gap 时双向审查。** 一个 Gap 可能是观察遗漏了有独立安全意义的事实，也可能是候选定义要求了目标安全性质并不需要的事实（RS-V 首次给出了后一种的完整见证）。以后登记 Gap 时同时写明两项：所缺事实是什么；该事实是否为目标性质所必需。后者若不必需，作为候选修订登记，不直接改冻结的定义。例：本文件 `UObsC.CLUnk` 的 Gap 所缺的是代理计算长度的证据，对“响应内容长度与转发内容一致”这一性质是必需的，因此保留为 Gap。

## 二十六、F301：V-C7 的未消费请求从观察导出（`theories/UV02U.v`）

`UV02T.h1q` 的第二跳完整性是 `UV02.QComplete []`，V-C7 的能力没有进入两跳判定（第二十节限制 3）。未消费列表其实不必声明：`UClose.Unconsumed o u` 本身是观察中的事实（读方关闭了连接、没有读到请求 `k`），`uncons o` 是它在已写请求中允许的最大列表。

- `uncons_ok`：`Unconsumed o (uncons o)`；`uncons_max`：任何满足事实的已写请求都在 `uncons o` 中。
- `qcomp_mono`：完整性对列表单调。
- `complete_nil_u`、`tcomplete_u`：空列表下完整的，用 `uncons` 也完整；`J21u` 只改第二跳的完整性，有效性与冲突与 `J21q` 定义上相同（`twfv_u`、`tconf_u`）。因此 `tsafe_u`：Safe 保持 Safe；`tviol_u`：违反集合不变；`tgap_u_of`：新的 Gap 原来也是 Gap。冲突判定没有任何放松，变化只在完整性层。
- `r_unread_u`：V-C7 的回归 `UV02.r_unread_safe` 不再需要声明，`UClose.sent_unread` 在 `h1qu` 下安全；`r_unread_q`：在 `h1q` 下不安全。

按第二十五节的双向审查：此前的 Gap 所缺的不是观察事实（事实已在观察中），而是接口把列表固定为空，属于候选定义多要求了一项声明。`UObsD`、`UObsC` 仍以 `J21q` 为基础，改用 `J21u` 留在下一步。

## 二十七、F302：V-C10 接入 RT 的 `two_slashes_gap`（当时为 OPEN，第三十五节闭合）

按用户裁决，F291 保持 OPEN，本轮不声称闭合。已查清的接入条件：

- 两跳的冲突判定只通过 `SFinal.tok_u` 比较目标的身份 `tid`，不读分类 `tcls`；分类只在第一跳完整性 `XOneView.vfull1` 中出现。因此 V-C10 只影响完整性层，不会放松任何冲突。
- 但 `view1` 中的 `tview` 只保留分类与身份，不保留请求目标的形式（origin-form、absolute-form）与方法之外的信息。`UTarget.tclass2` 需要原始的 `fview` 才能区分"origin-form 的整服务器目标"与其他不受支持的目标；只在视图上放宽 `vfull1`（例如接受任何带身份的 `TUnsupported`）会把 V-C10 没有批准的形式一并放进来，不可取。
- 可行的路径：在 RT 的第一跳观察中用 `RCore5.tview_of` 的候选版本（分类取 `tclass2`）构造请求视图，得到候选的 `observed_as`，再证明它与原观察只在第一跳请求视图的分类上不同，冲突与有效性因 `tok_u` 不读分类而不变，最后在 `RTRight.right_safe` 中以"`tclass2` 给出 `TIdent`"替换 `known_targets`（它只在 `RTRight.job_full` 中用到）。这需要重做 `RTRight` 中依赖 `observed_as` 的完整性证明，作为下一项独立任务。

## 二十八、第十九节后续义务的分别论证（请求完整性与目标身份）

按第十九节的要求，逐项找"违反该义务而响应归属正确"的执行，判断它是否是独立的通信错误；按第二十五节，同时审查所缺事实是否为目标性质所必需。本节是论证与登记，所用见证来自 RS-V（用户 10:39 验收通过），未改任何冻结定义。

**一、请求完整性（AllRead、OriginsRead：源站读完请求）**

RS-V 的 `blind_pair` 给出两条执行 `lost_unread` 与 `behind_back`：同一代理历史、相同的近端观察、Done 成立、提前答复候选 EOK 成立（响应归属正确），区别只在源站读了多少（0 字节与 10 字节）、是否作答（无与 400）。RS-V 又证明 `OK ⇔ EOK ∧ Heeded`（Heeded：作答的源站都读完了请求）。据此分两种情况：

1. 源站没有作答、也没有读完（`lost_unread`）。客户端收到代理的 502，没有任何源站响应被交付，也没有剩余字节被当作新请求解析。这里没有独立的通信错误：要求"源站读完"是**过严**。
2. 源站读了一部分就作答（`behind_back`）。危险不在于"没读完"本身，而在于未读的剩余字节可能在同一连接上被解析为下一条请求（走私的核心）。在 `behind_back` 中连接随后不再复用，剩余字节没有被当作请求，所以这条执行也没有独立的通信错误。

结论：目标性质需要的不是"源站读完请求"，而是"源站未读完的请求剩余部分，永远不会作为另一条请求的开头被解析"。**候选（登记，未应用）V-C11：** 以"剩余处置"义务替换 AllRead/OriginsRead：对每条源站未读完的请求，该上游连接在剩余部分被读作新请求的起点之前关闭（或代理不再在其上写入新请求）。它保留了反方向的义务（REF-T3 的教训：不只问"响应是否归属正确"，还要问"请求字节是否只被解释一次"），并在 `lost_unread`、`behind_back` 上判 Safe。需要的事实（上游连接何时关闭、之后是否再写）在 HF-X 的连接状态中已有；接入时须证明：违反 V-C11 的执行存在被重复解释的字节，这一方向由 SD-TR 的候选充分性检验（RS-V 验收第六节）覆盖。

**二、目标身份（第一跳请求的身份可由模型做出）**

违反该义务而响应归属正确的执行：RT 的 `two_slashes`（路径 `//x`，v0.1 分类为不受支持，代理正确转发、响应归属正确）。这条执行没有通信错误；Gap 的原因是 v0.1 做不出身份，V-C10 已处理（第十六、二十七节）。

但这一义务不是过严：两跳冲突判定通过 `tok_u` 比较两跳的目标身份（第二十七节），身份缺失时 `tok_u` 恒真，代理改写目标（把请求发往另一资源）就无法被判为冲突。所以目标身份是**另一项性质（目标保持）的证据义务**，不是响应归属的义务：缺少它时应判 Gap 而不是 Safe，否则目标改写会被漏判。保留该义务，并在登记时注明它服务的性质是目标保持，与 RS-IV 所说"在响应归属维度上更精确"不矛盾：SD-TR 只裁决响应归属，HCC-X 同时裁决目标保持。

**三、对统一定义的影响**

v0.2 的 Safe 按性质分开写明所需证据：响应归属（SD-TR 的 `DDone` 与 `DMis`）、请求字节只解释一次（候选 V-C11）、目标保持（目标身份）。每项的 Gap 只由该项缺失的证据引起，不再用一个整体的完整性条件同时承担三项。这是第二十五节"双向审查"的第一次应用。V-C11 的处理：协调者先选择只登记为候选、暂不接入 v0.2，等 SD-TR 的候选充分性结果，待用户评审。

### 补：V-C11 不排除"读过结尾"的执行，另登记 V-C12（SD-TR 10:51）

SD-TR 的充分性检验（`TRGround`，SD-TR-III，尚未进 PR）给出反例 `overrun`：请求 0 占 [0,10)，请求 1 占 [10,20)，源站从 0 开始读了 15 个八位组后作答，响应混入了请求 1 的内容；EOK 成立而独立定义的归属正确 `Right` 不成立（`ground_runs` 第三项）。V-C11 对它无内容：请求 0 已读完且读过了头，没有剩余；请求 1 从未被当作新请求开始。V-C11 管**读得过少**，这里是**读得过多**。

**候选（登记，未应用）V-C12：** 采用 SD-TR 的 `kept_in`：对每个已开始作答的请求，"起点 + 作答时已读的八位组数 ≤ 该请求的结尾"，读取数来自执行状态。SD-TR 的结果：`right_sound`（登记属实时 Judge 推出 Right）；`right_exactly`（另加 Once、Shown 与其余事实自洽时等价）；`false_records`（登记不属实时判定无效）；`overrun_later`（作答之后才读过结尾不影响归属，但其后同连接的请求由 EOK 拒绝）；`overrun_ended`（源站登记了结尾时 EOK 已能拒绝）。

V-C11 与 V-C12 合起来是请求字节"恰好解释一次"的两个方向：剩余不被当作新请求（不少读），作答前不读入下一请求（不多读）。两者都只登记，接入 v0.2 待 SD-TR-III 的 PR 与用户裁决。边界：模型假设请求与响应各自一次写入，不含边读边转发。

## 二十九、v0.2 冻结清单第 3、6 项（`theories/UFinal.v`）

**第 3 项（最终判定改到 `J21u`）。** `UObsD` 的判定只经有效性（`UCand2.TWFV`）、冲突（`UCand2.TConflictV`）与 `UObsD.DDone`（第二跳的读取、`finalB`、`Disposed`）读 `UV02T.J21q`，都不读第二跳的完整性 `pcomp`，而 `UV02U.J21u` 只在这里不同。所以判定在 `J21u` 下不变（`valid_u`、`conf_u`、`done_u`、`disposed_u`，都由定义相等证明）。F301 对最终判定没有增量，原因是 F303 的 `DSafe` 以 `DDone` 代替了 `TCompleteR`；V-C7 留在 `UV02U` 的两跳层（`UV02U.tsafe_u`）。按第二十五节的双向审查，这说明最终判定不再需要第二跳的完整性声明。

**第 6 项（写明执行域）。** `UDomain` 的判定与 SD-TR 的 `TRObs` 判定一致（`safe_in_iff`、`viol_in_iff`）。v0.2 最终判定的执行域为 `TRHcc.FDom jobs`（首轮域中由这些作业产生、只含最终响应的执行），观察为 `TRBegun.new_view`：
- `dsafe_in`：`UObsD.DSafe o` 推出在该域上对"正确且了结"为 `SafeIn`；
- `dviol_in`：在 `TRVerdict.Plain_names` 下，`UObsD.DViol o` 推出在该域上对"正确"为 `ViolIn`；
- `dgap_domain`：该域上的 `GapIn` 观察，任何观察谓词都不能判定"正确且了结"。

## 三十、v0.2 冻结清单第 2 项：响应中的请求专用字段，候选 V-C13（`theories/UConvR4.v`，登记，未应用）

`UConvR.fwd1r` 要求网关在响应中保留 Host、Max-Forwards、Proxy-Authorization；RT 的网关去掉它们，所以 SD-TR 需要 `TRVerdict.Plain_names`（响应中没有这三个字段）才能证明正确网关不冲突。这三个是请求字段（RFC 9110 第 7.2、7.6.2、11.7.2 节），在响应中没有含义，去掉不改变响应的意思。

候选 V-C13 `fwd1r3`：这三个名字在响应中允许被去掉（转换后的响应没有该字段）；其他任何改动仍是冲突；其余名字照 `fwd1r` 判。结果：`fwd1r_r3`（`fwd1r` 推出 `fwd1r3`，只放宽这三项）；`kept_r3`、`fwd_r3`（`fwd1` 保留、且转换后响应没有这三个字段的转换，在 `fwd1r3` 下保留，对上游响应不加条件，`Plain_names` 的下游一半不再需要，上游一半本来不需要）。

这改的是冲突关系，所以按长期原则只登记，待用户裁决；它不是为完整性放宽冲突：它只移动"转换后响应缺少一个在响应中没有含义的字段"的执行。采纳后，SD-TR 的 `conflict_any` 可以去掉 `Plain_names`，需要 SD-TR 重写其中的 `kept_r` 与 `fwd_r` 两处。
V-C11 与 V-C12 合起来是请求字节"至多解释一次，并且解释给正确的事务"的两个方向：剩余不被当作新请求（不少读），作答前不读入下一请求（不多读）。不是"恰好解释一次"：合法丢弃的字节可以从未被解释（用户 10:58 评审第五节）。两者都只登记，接入 v0.2 待 SD-TR-III 的 PR 与用户裁决。边界：模型假设请求与响应各自一次写入，不含边读边转发。

## 三十一、#888 合入前的限制说明（用户 10:58 评审）

**F307：长度检查输入的未知状态。** `UObsC.clv` 把视图中未知的字段（`vf = None`）当作没有 Content-Length，`judge_at` 把未知的内容（`vc = None`）当作空内容。这把"已确认不存在"与"尚不知道"合并了，三值判定可能在输入阶段就丢失 Unknown。目前没有接口保证进入 `judge_at` 的视图已知。后续（F307）：证明相关视图必然已知，或者把未知输入直接判为 `CUnknown`。

**F308：`CLAt` 的覆盖性。** `CLConf` 与 `CLUnk` 都用存在量词定义。若缺少请求方法、状态或来源关联，使某个应当检查的响应不满足任何 `CLAt`，两者都不成立，`CSafe` 不会因此判 Gap。目前未发现可达的错误 Safe 执行，但源码层面未排除。后续（F308）：证明每个适用响应都有 `CLAt`，或在建立不了上下文时判 Gap。另外，`cl_judge` 对原值不变直接返回 `COK`，含义是"没有出现长度转换错误"，不证明原始长度本身正确，后者由单跳性质负责。

**归属子判定与完整判定的区别。** `UObsD.DSafe`、`DViol`、`DGap`（F303）是**响应归属子判定**：只由 `DMis`（归属冲突）与 `DDone`（了结）以及两跳的有效性与冲突决定，SD-TR 的 `TRBegun` 与 `TRVerdict` 证明它们在首轮域上准确。`UObsC.CSafe` 等在其上加了 Content-Length 判定，仍不是完整判定：请求边界（V-C11、V-C12 及其统一形式）、目标身份（F302）、第二跳未消费请求的执行语义（F301 的最终整合）都还没有接入同一个判定接口（F311）。历史回归 `TRBegun.regression` 用的是 `TRBegun.judged`，尚未在最终整合的判定上重跑（F312）。在 F311、F312 完成之前，本文件中的 Safe 只指响应归属子判定意义上的 Safe。

## 三十二、F307、F308：长度检查的未知输入与覆盖性（`theories/UObsC.v`）

- F307：`judge_at` 不再把未知字段当作没有 Content-Length、把未知内容当作空内容。B 跳视图未知、任一跳字段未知或 A 跳内容未知时，判定直接为 `CUnknown`（`unknown_in`），从而进入 Gap。原来的 `clv` 已删除。
- F308：`CLCover`：每个转发的响应（`RelayAt`：A 跳写出、来源为 B 跳读到的某个响应）都有 `CLAt` 上下文（方法与状态）。`CSafe` 要求 `CLCover`，`CGap` 在它不成立时成立。`safe_covered`：`CSafe` 下每个转发的响应都在其上下文中检查过，结果为 `COK`。`kept_ok` 改为以已知输入陈述。

这解决第三十一节记下的两项限制；`cl_judge` 对原值不变返回 `COK` 的含义（没有长度转换错误，不证明原始长度正确）不变。

## 三十三、F310：V-C13 的回归（`theories/UConvR4.v`）

V-C13 写成可评审的候选并附回归：带 `Host: a` 的最终响应转发为不带 Host，`fwd1r` 判冲突、`fwd1r3` 不判（`r_host_dropped`）；转发为 `Host: b`，两者都判冲突（`r_host_changed`）。`fwd1r_r3` 说明 `fwd1r3` 只放宽这三个名字的"去掉"一种情况。仍待用户裁决。

## 三十四、F304 至 F306：与 SD-TR-III 对齐（#895，`TRConsume`）

SD-TR-III（#895）给出统一候选 `TRConsume.Intact`：起点正确，且任何时刻不越过结尾。SD-II 直接采用它，不另写一份：

- `intact_two`：`Intact` 等于 `Starts`（没有请求从另一请求内部开始，对应 V-C11）加 `Within`（任何时刻不越过结尾，对应 V-C12 的全时刻版本）；`kinds_apart`：两者互不蕴含。
- F305：`intact_judge`：EOK 加 `Intact` 推出归属判定 Judge；反向不成立，见证 `overrun_later`（`later_apart`）。所以作答前越界只影响归属，作答后越界由 `Within` 单独负责。作答前后由每条连接按请求登记的消费量（起点、至今计入多少）与作答时的读取量区分；缓冲预读没有登记，不算逻辑消费（SD260 裁决不变）。
- F306：集合表述 `Sets` 缺少起点（`sets_short`），补上后与 `Intact` 等价（`sets_start`，前提是每个交换在一条连接上至多一个请求）；不同请求的消费不相交在字节流上自动成立（`octets_once`），不必作为条件。`Intact` 不检查源站认定的结尾（`end_short`），仍由 EOK 对 Consumed 的检查负责。
- F304：只要有剩余，源站下一步就能把它当作新请求，与是否再写入无关（`rest_open`）；连接已停止也一样（`rest_undecided`）。充分的终止依据是源站不再从该连接消费（`rest_sealed`）。所以 V-C11 原条件中"代理不再写入新请求"删除，改为：未消费的剩余仍归属原请求，或有 `rest_sealed` 意义上的终止依据；只缺终止依据判 Gap，出现错误解释才判 Viol。

边界：`Intact` 对完整边界安全是否充分没有证明，也没有绑定到 RTSys 或 REF。下一步由 SD-II 在 HCC-X 观察上写出对应条件，SD-TR 证明它与 `Intact` 一致。V-C11、V-C12 仍只登记，待联合裁决。

### 补：`Intact` 在 HCC-X 观察上的对应条件（`theories/UConsume.v`）

在一条 HTTP/1.1 跳的观察 `XOneH1B.hobs` 上，读方已取的请求是 `br`（完整）与 `bp`（进行中），写方的是 `bw`，各带字节区间。`HStarts`：每个已取或已开始的请求都从某个写出请求的起点开始；`HWithin`：不越过它所在写出请求的结尾；`HIntact := HStarts ∧ HWithin`。`HSealed`（读方已关闭，`brc`）是 F304 的终止依据，`HRest` 表示有写出请求没被完整取走；有剩余而没有 `HSealed` 判 Gap。`hintactb_ok` 给出有限观察上的判定。回归：`r_unread`（写出未读：完整、已封闭、有剩余）、`r_overrun`（SD-TR 的 `overrun` 形状：起点对、越过结尾）、`r_midstart`（从请求内部开始：起点错、未越界）。`HIntact` 与 `TRConsume.Intact` 在 SD-TR 观察到的执行上一致，由 SD-TR 证明。尚未接入最终判定（F311）。

### 补：`HSealed` 改为独立字段；`brc` 不是终止依据（SD-TR 11:08）

SD-TR 证明（`TRConsumeHcc`，依赖 #893 与 #895）：`intact_seen`（观察如实显示已写区间与每个已开始请求的起点和至今计入位置时，`Intact` 当且仅当每条连接满足 `HIntact`），`starts_seen`、`within_seen`，`shown_of`、`intact_shown`，`rt_intact`（RT 的可达执行都满足 `HIntact`；RT 的源站要么整条取走、要么不取，只能检验接受的一面）。`bp` 的结尾须取当前已计入的位置。

但 `brc` 不能作为终止依据：在 `RTObs.hopB` 中它表示"至今的读取都已登记"，不是"以后不再读取"（`brc_always`：RT 任意时刻 `brc` 为真；`brc_no_seal`：`half_right` 第 5 步 `brc` 为真、有剩余，第 6 步源站就取走了那个请求）。因此 `UConsume.HSealed` 改为独立字段：`sealed_obs` 带 `so_stop`（读方连接已结束，且之后不再从中读取），由读方的执行语义给出，RT 上的绑定由 SD-TR 证明；`HRestGap`：完整、有剩余而没有封闭，判 Gap。`r_unread`：没有封闭时为 Gap，有封闭时不是。

**同一问题影响 F301。** `UClose.Unconsumed`（V-C7）与 `UV02U.uncons` 都以 `brc = true` 为前提，所以 `UV02U` 的 Safe 增量（`tsafe_u`、`r_unread_u`）在读方仍可能继续读取的执行上没有依据。这正是用户对 F301 的担心（"截至当前没有读取"不能解释为"以后不可能读取"）。处理：F301 的最终整合维持 OPEN；最终判定不依赖它（`UFinal`：`UObsD` 的判定不读第二跳完整性）；`UV02U` 在 F311 中改为以 `so_stop` 代替 `brc`，在此之前不作为安全结论使用。

## 三十五、F302：V-C10 接入 RT，`two_slashes` 判 Safe（`theories/UTargetRT.v`、`theories/UTargetRT2.v`）

第二十七节的障碍是视图不保留目标形式。进一步分析表明可以在视图上区分：OPTIONS 目标中被 v0.1 判为不受支持、又有身份的，星号形式与整服务器的 absolute-form 的身份路径都是 `/`（空路径的 `path_norm`），只有 origin-form 的 `//x` 一类路径不是 `/`。

- `unsup2_ident`：分类为 `TUnsupported`、方法为 OPTIONS、有身份且身份路径不是 `/`，则 V-C10 的分类为 `TIdent`。
- `vfull2`：`vfull1` 的目标条件放宽为 `tok2`（`TIdent`，或上面这一种情况）。`vfull2_sound`：`vfull2` 接受的目标身份都是 V-C10 做出的身份；`vfull1_2`：`vfull1` 推出 `vfull2`。反方向不声称：路径规范化后为 `/` 的 origin-form（如 `//x/..`）不被接受。
- 候选第一跳协议 `x1p2`（`XTwo.x1p` 以 `vfull2` 代替 `vfull1`），`J21v := jd x1p2 h1p p1 v1of`；有效性与冲突与 `XTwoEx.J21` 相同，冲突没有放松。
- `hop_a_complete2`、`right_complete2`、`right_safe2`：RT 的第二层定理，以"每个作业的视图满足 `vfull2`"（`Known2`）代替 `RTRight.known_targets`，证明是 RT 原证明只改这一个前提；`known_known2`：原前提推出新前提。
- `two_slashes_safe`：RT 的 `two_slashes`（v0.1 下为 Gap）在 `J21v` 下为 Safe；`two_slashes_both`：同一执行在 `J21` 下 Gap、在 `J21v` 下 Safe。F291 与 F302 闭合。

7 条定理 Print Assumptions 闭合。尚未做：REF 的 HTTP/2、HTTP/3 来源（`RSH2.h2_wide_gap`、`RSH3.h3_wide_gap`）是否同一原因；`J21v` 接入最终判定接口（F311）。

### 补：RT 上的封闭依据（SD-TR 11:13，`TRConsumeHcc`，候选）

`rt_sealed`：RT 上 `so_stop` 取源站已关闭自己的连接（`x_shut`）。`stop_seals`：从这样的状态出发，之后无论发生什么（重置、放弃、代理的任何选择），`so_stop` 保持为真，不再出现 `ETake`，已取的不变，源站已收到未解析的内容也不再被取走。`end_shut`：代理看到连接结束时源站必已关闭。`sealed_runs`：`closed_untaken` 有剩余、`HIntact` 成立且已封闭，不是 Gap；`half_right` 第 5 步是 `HRestGap`。

边界：`stop_seals` 成立，是因为 RT 的源站关闭后就不再解析已收到的内容。真实源站可能关闭写方向后仍处理缓冲，所以其他系统的 `so_stop` 必须各自证明，不能只凭传输层关闭来设。`TRConsume.Intact`、`Judge` 与这些结果都来自 SD-TR-III（#895），是候选，用户尚未评审；合入 main 不代表采用。

## 三十六、F311：统一的最终判定接口（`theories/UFinalI.v`）

把已登记的各部分放进一个记录 `obsF`（`UObsC.obsC` 加第二跳的封闭依据 `of_seal`）和一组判定：

- 有效性 `FValid`：`UObsC.CValid`（V-C9 的两跳记录检查，长度日志绑定到写出）。
- 冲突 `FConf`：`UObsC.CConf`（两跳冲突、`DMis`、长度冲突），或第二跳的请求消费不满足 `HIntact`。
- 完整性 `FDone`：`DDone`（V-17）；第一跳每个视图满足 `vfull2`（V-C10 做出的目标身份，F302）；每个转发响应的长度在上下文中检查过且已知（F307、F308）；第二跳没有"有剩余而未封闭"（F301 与 F304，用封闭字段而不是 `brc`）。

结果：`fverdicts`（互斥）；`fsafe_csafe`、`fsafe_dsafe`（最终 Safe 推出各部分的 Safe，没有放松）；`cviol_fviol`（各部分的违反仍是违反）；`intact_viol`（消费不完整即违反）；`rest_gap`（有剩余而未封闭为 Gap，不是违反）；`unknown_fgap`（长度未知为 Gap）。6 条定理 Print Assumptions 闭合。

接口中哪些候选算数由用户决定：消费条件来自 SD-TR-III 的候选 `TRConsume.Intact`（#895，尚未评审）；V-C13 不在接口中。F312（在此接口上重跑历史 21 项、SD-TR 正反对照、HS、RT、RS 适用执行）是下一步。

## 三十七、用户对 SD-TR-III（#895）的验收与 v0.2 冻结清单（11:22）

裁决中与 SD-II 有关的部分：

- `Judge` 作为限定执行域内的响应归属参考规约（`right_sound`、`right_exactly`，限定：`Run true` 的登记真实性由具体执行证明；等价性依赖 `Once`、`Shown`、`EOK (unplaced …)`；`Right` 是保守的字节来源语义）。不能把任意 `¬Judge` 解释为归属错误。
- 请求边界的统一候选 `BoundaryOK = Starts ∧ Within ∧ EndCorrect`，暂不冻结。`EndCorrect`（已宣告结束的请求结尾正确）由 SD-TR-IV（TR31）提取；`end_short` 说明只有 `Intact` 不够。V-C11 取消单独接入；V-C11、V-C12 与结尾正确性合为这一统一候选。修正表述：少读本身可以合法，违反 `Starts` 的是把剩余重新解释为另一条请求。
- 响应归属与请求边界是两项独立的安全义务（`later_apart`）。`UFinalI` 据此把冲突分为 `FConfR`（归属，`UObsC.CConf`）与 `FConfB`（边界，目前为 `¬HIntact`），`fviol_kind` 指出违反属于哪一项。
- 停止写入、关闭连接、停止读取、解除通信义务分别建模。判定原则：已发生边界错误为 Viol；已证明剩余得到合法处置且其他义务了结为 Safe；只知道连接关闭、无法确定剩余如何处置为 Gap；能否推出合法处置尚无证明为 OPEN。`UConsume.so_stop` 对应"停止读取"；`rest_sealed` 是充分条件，以后应允许其他合法处置（继续完成原请求的消费、有依据地丢弃）。

**v0.2 冻结清单（更新）：**

| 项 | 状态 |
|---|---|
| 目标身份（F302） | 已接入 RT，`two_slashes` 判 Safe |
| 允许转换规则（V-C13，F310） | 候选，附回归，待用户裁决 |
| 观察证据真实性：长度证据与执行动作绑定（F309） | 已做（`UObsCE`）；具体代理的生成记录各自证明 |
| 未知状态传播与覆盖（F307、F308） | 已做 |
| 部分消息、未消费消息、在途事务（F301、F304） | 统一接口中以封闭字段处理；RT 上封闭依据已证（SD-TR） |
| 请求边界 `BoundaryOK` | **依赖 SD-TR-IV**：TR31（`EndCorrect`）、TR32（充分性）、TR33（具体执行接入）的结果决定 v0.2 如何接入 |
| 统一判定接口（F311） | `UFinalI`，归属与边界分开 |
| 完整回归（F312） | 未做，在 SD-TR-IV 之后的最终接口上进行 |

## 三十八、F309：长度证据绑定到代理自己的生成（`theories/UObsCE.v`）

`genrep` 是代理的生成记录：对每个写实例，它生成的表示（HEAD 或 304 时为 GET 或 200 本应携带的内容）。`EvFrom c g`：`oc_len` 恰好是 A 跳写出的响应按次序对应的表示长度。

- `evfrom_bound`：写实例互不相同时，这样的日志满足 `UObsC.EvBound`；
- `lookup_rep`：为某个写实例查到的长度就是代理为它生成的表示的长度；
- `ok_rep`：在没有内容的响应上，判定只有在写出的值是代理自己生成的表示长度的十进制形式时，才接受一个改写过的 Content-Length（单向：接受推出相等）。写出的值不能证明自己，代理没有计算过的值不被接受。

3 条定理 Print Assumptions 闭合。边界：`genrep` 由各代理自己的执行语义给出（转换表示的代理，由它的转换给出），这是各系统的义务；RT 的网关不改转发响应的长度，不需要生成记录。用户评审中的 F298"来源仍待证明"由此变为：来源接口已定义并与判定绑定，具体代理的生成记录各自证明。

## 三十九、BoundaryOK 接入最终接口（`theories/UBoundOK.v`，候选，草稿）

SD-TR-IV（#896，尚未评审）：`TRBound.BoundaryOK = Starts ∧ Within ∧ EndCorrect`，`bound_exactly`：它成立恰当没有请求被解释错。`UBoundOK.HEndOK`：读方完整取走的请求（`br`）在它起点所在的写出请求的结尾结束；`HBoundOK := HIntact ∧ HEndOK`，`hboundb_ok`；回归 `r_short_end`（写出 [0,10)、完整取走为 [0,5)：完整但结尾错）、`r_unread_ok`。`UFinalI.FConfB` 改为 `¬HBoundOK`（`bound_viol`；`intact_viol` 由它推出）。`br` 的结尾指宣告的结尾，包括作答后丢弃到该结尾的内容，不是已计入处。SD-TR 已证（`TRBoundHcc`，依赖 #896，#896 合入后收入本 PR）：在新记录 `Ended`（`br` 取宣告的结尾，`bp` 取已计入处，只登记未宣告结束的请求）上，`HEndOK` 与 `EndCorrect` 等价（`ends_seen`）；在条件 Tidy（宣告结束后不再为该请求计入内容）下，各连接上的 `HBoundOK` 与 `BoundaryOK` 等价（`bound_seen`）；RT 的任意可达执行满足 `HBoundOK`（`rt_bound`）。局限：`HBoundOK` 看不到宣告结束之后的多读，那时区间已固定。`two_seen` 只说明被误读的执行 `late_more` 的观察通过 `hboundb`；它给出的两份区间列表并不相同，所以没有证明两条执行的完整投影相同而 `BoundaryOK` 相反（这是 SD-TR-V 的 TR38）。

## 四十、F312：最终接口上的回归（第一部分，`theories/UFinalR.v`）

（本节写于 F314 之前，其中 `FConfR` 与 `dviol_fviol` 的陈述已由第四十四、四十五节取代。）

- `final_viol`、`final_ill`：只有两跳记录的最终观察 `embed t` 上，`UV02T` 的两跳违反是最终违反（属于归属冲突 `FConfR`），记录无效仍无效。冻结 21 项中的两跳单元 PH-21、PH-28、PH-29、PH-30 在最终接口上保持判定：`r_f30`、`r_f29`、`r_f21two`、`r_f28`、`r_m21`、`r_m28`（违反），`r_m30_ill`、`r_m29_ill`（记录无效）。
- `dviol_fviol`：`UObsD` 的违反（`DMis` 或两跳冲突）在没有长度日志时是最终违反，SD-TR 的 Viol 对照（`half_wrong`、`begun_wrong`，经 `TRVerdict.final_runs`）因此保持 Viol。
- `hop_b_final`：一跳的 v0.2 违反（`UV02.QViol` 的冲突部分）在任何以它为第二跳的有效两跳记录中都是最终违反（经 `HopConf`）。冻结 21 项中以一跳陈述的单元由此在代理之后出现时保持违反；这里没有为每项构造两跳记录。
- `dsafe_fsafe`：`UObsD` 的 Safe 加上其余义务（长度检查、目标身份、边界、没有未封闭的剩余）即最终 Safe。SD-TR 的 Safe 对照、一跳单元、HS、RT、RS 执行在最终接口上的回归是 F312 的后续部分。

## 四十一、F312：完整 BoundaryOK 接入（`theories/UFinalB.v`，`theories/TRBoundHcc.v`）

用户 12:01 验收：`BoundaryOK` 是 SD-TR 的正式请求边界参考规约。最终判定的边界冲突 `FConfB f := ¬HBoundOK (hopB f)`，`HBoundOK = HStarts ∧ HWithin ∧ HEndOK`（三项全部覆盖）。

- 与 SD-TR 规约的对应（SD-TR 证明，`TRBoundHcc`）：`ends_seen`（`EndCorrect` ↔ 各连接 `HEndOK`，无附加条件）；`bound_seen`（在 `Tidy` 下 `BoundaryOK` ↔ 各连接 `HBoundOK`）；`rt_bound`（RT 任意可达执行满足 `HBoundOK`）；`two_seen`（没有 `Tidy` 时，宣告结束后的多读可以通过观察：被误读的 `late_more` 通过 `hboundb`；它的两份区间列表不同，不证明完整投影不可区分，后者是 TR38）。观察缺口（用户提议增加一位 `Late`）由 SD-TR-V（TR36–TR38）与本线联合处理，处置之前 v0.2 不冻结。处置见下一段。
- 错误宣告结束直接判违反：`UFinalB.wrong_end_viol`：源站在 `x` 宣告一个请求结束，而它起点所在的写出请求在 `b ≠ x` 结束，则该连接上任何有效的最终观察都是违反，不是 Gap，也不是 Safe；证明不查看任何完整性条件。`unstarted_viol`：从不是写出请求起点的位置开始计入的请求同样判违反。
- `misread_conf`、`misread_not_all`：在 `Tidy` 下，被误读的执行（`TRBound.Misread`）至少有一个连接有边界冲突；它各连接的有效最终观察不可能全都不是违反。

## 四十二、F316（第一部分）：SD-TR 的 Safe 对照接到最终接口（`theories/UFinalS.v`）

- `final_of s`：RT 记录的最终观察：`obsD_of s`、空长度日志、终止标志取源站是否已关闭（`x_shut`，即 `TRConsumeHcc.rt_sealed`）。
- `restb`、`restb_safe`：长度检查（`clokb`：每个转发的响应原样保留或删除 Content-Length，且有方法与状态上下文）、hop A 的目标身份（`fullsb`）、边界（`hboundb`）、剩余（`norestb` 或终止标志）在有限观察上判定；`DSafe` 加上它们即最终 Safe。
- `safe_runs`：`TRVerdict.final_runs` 中全部 13 个 Safe 执行在最终接口上是 Safe。`sealed_rest`：其中 `closed_untaken`、`closed_half` 两个在 hop B 留有未取走的请求，靠源站关闭这一终止证据。
- 修正（`UFinalI.FDone.fd_targets`）：原来写成 hop A 的一跳 `Complete vfull2 final1`，比说明（"每个 hop A 视图 `vfull2`"）强：`Complete` 还要求 hop A 记录完整、交换结束，而客户端放弃的交换由 `DDone` 处置。`abandoned_incomplete`：客户端在任何响应写出前重置流的 `half_right`，SD-TR 判 Safe、`DDone` 成立，旧条件却判 Gap。现改为 hop A 请求和响应两个方向的 `Full vfull2`。这只削弱完成性条件中多出的部分，不改变任何冲突判定。

### 四十一（续）：读方的一位标志，去掉 `Tidy` 前提（`TRLate.v`、`TRLateHcc.v` 来自 SD-TR-V，`UFinalB` 第二部分）

- 最终观察增加读方标志 `UFinalI.of_late`（按连接，与 `of_seal` 并列），`FConfB f := ¬HBoundOK (hopB f) ∨ of_late f = true`。标志的含义是 `TRLate.LateOn s c`：在该连接上，已宣告结束的请求又被计入内容；读方自己可维护它（`late_step`），一旦为真不再变假（`late_for_good`），不涉及写方。
- SD-TR 的主定理 `TRLateHcc.bound_bit_on`：各连接 `Ended`、标志为真当且仅当 `LateOn` 时，`BoundaryOK s ↔ ∀c, HBoundOK (o c) ∧ l c = false`，不再需要 `Tidy`。接入：`UFinalB.bound_final`（`BoundaryOK` 恰当各连接的最终观察都没有边界冲突）、`late_viol`（多读即违反）、`misread_final`（被误读的执行不可能各连接都不是违反）。
- 一位是必要的：`TRLateHcc.same_seen`：宣告结束后一次丢弃 3 个八位组，一次把它们计入原请求，两条执行在每条连接上的 `ended_of`、事实记录、流上内容和读取位置都相同，只有前者满足 `BoundaryOK`；`no_judge`：只看投影与事实记录的判定器不存在。
- `TRLateHcc.real_not_late`：RTSys 上标志恒为假，`UFinalS.final_of` 取 `false`，RT 回归不变。`TRLateHcc.joint_bit`、`TRLate.joint_short`：与 `Judge` 合用时 `Judge ∧ BoundaryOK ↔ EOK ∧ Within`（TR35）。
- `TRLate.v` 也在 SD-TR 线的 PR 中，内容相同。

## 四十三、F313：V-C13 正式接入（`theories/UConvR5.v`）

用户裁决（12:01）：V-C13 登记为 **HCC-X 在当前标准字段语义域内认可的响应转换**。不宣称一般 RFC 合规性（RFC 9110 对未识别字段另有转发要求）；批准删除 `Proxy-Authorization` 不代表认可向客户端泄露凭据，凭据保密是另一项性质，这里不判定。

- `jdq3`、`J21r`：两跳判定器，响应转换用 `UConvR4.fwd1r3`，其余与 `UV02U.J21u` 相同；`convr_r`、`conf_r_u`：`J21r` 下的冲突都是原来的冲突；`wfv_r`：记录有效性不变。
- 回归（三个字段各四种）：`host_cases`、`maxf_cases`、`pauth_cases`：原样保留允许；完全删除允许（`fwd1r` 下是冲突，只有这一种变化）；修改字段值是冲突；上游没有而下游新增是冲突。
- 以上只针对原本受端到端保留检查的字段，既有逐跳字段规则不变。

## 四十四、F314：最终冲突的分类（`UFinalI`、`theories/UFinalK.v`）

`FConfR` 原来就是 `UObsC.CConf`，其中还包含长度转换冲突，把它整体称作响应归属不准确。现分四类（不要求互斥），`FConf` 是它们的析取：

| 类别 | 定义 | 推出什么 |
|---|---|---|
| 归属 `FConfA` | `Assoc`、两跳 `Orphan`、`DupRelay`、`DMis` | `attr_dup`（真实的重复交付）、`attr_orphan`（没有客户请求的上游请求）、`attr_mis`（SD-TR 域内恰为误投）；`Assoc` 尚无独立解释 |
| 转换 `FConfT` | `ConvQ`、V-C13 下的 `ConvR`、长度冲突 | `trans_convq`（真实转发的写出请求不是读入请求的转换）；长度冲突：转发的 Content-Length 不是代理所写内容在其上下文中的长度；`ConvR` 只由转换规则本身判定，没有独立解释，属于用户表中"消息转换 仍需明确覆盖范围" |
| 单跳 `FConfH` | 任一跳上 v0.2 单跳语义的冲突 | 按条款由 `UErr`、`UErr3` 解释 |
| 边界 `FConfB` | `¬HBoundOK` 或读方多读标志 | `UFinalB.wrong_end_viol`、`unstarted_viol`、`bound_final`、`late_viol`、`misread_final` |

`fconf_old`：新的冲突都是原来的冲突（或边界冲突）；`fconf_vc13`：原来是冲突而现在不是的，恰是只有 V-C13 所允许变化的转发响应。`fsafe_csafe`、`fsafe_dsafe` 改为在没有 V-C4 `ConvR` 时成立；`cviol_fviol` 在 V-C4 的 `ConvR` 都是 V-C13 的 `ConvR` 时成立。

## 四十五、F315（两跳部分）与 F316 的执行域

- 冻结 21 项的两跳单元在最终判定器上保持违反，并标明类别：PH-30、PH-29、PH-21（`r_f30`、`r_f29`、`r_f21two`、`r_m21`）为单跳冲突；PH-28（`r_f28`、`r_m28`）为转换冲突（`ConvQ`）；机制观察 PH-29、PH-30（`r_m29_ill`、`r_m30_ill`）仍为记录无效。它们都不经 `ConvR`，V-C13 不改变任何一项。
- 一跳单元：`solo o` 以 `o` 为第二跳、第一跳取 PH-21 重建的记录、没有转发行。`solo_viol`：一跳的 v0.2 违反（`UV02.QViol`）在其上是最终违反（单跳类）。以 `QViol` 陈述的一跳单元（`UV02R.boundary_Q` 至 `x_component_Q`，以及 `f02_Q`、`f21_Q`、`m02_Q`）因此在最终接口上保持违反；具体的 `r_f02`、`r_f21`、`r_m02`。`hop_b_final`：在任何以它为第二跳的有效两跳记录中同样如此。
- SD-TR（F316）：`TRVerdict.final_runs` 的 21 个执行全部在最终接口上保持判定：13 个 Safe（`UFinalS.safe_runs`），5 个 Viol（`viol_runs`，误投，归属类，`dmis_fviol`），3 个 Gap（`gap_runs`，没有新增冲突，了结仍缺）。执行域：RTSys 首轮域（单代理、两跳、前端 H2、上游 H1，源站总是正确读取完整请求）。
- HS（F316）：HS 的执行是一跳的。其违反经 `solo_viol` 成为最终违反；其 Safe（如 `UHead.head_f260` 的 HEAD 执行在 V-C8 下）只说明单跳类没有冲突，最终 Safe 还需要两跳的了结、目标身份、长度和边界义务，不在 HS 的一跳执行域内，未声称。
- RS（F316）：REF 一侧的 `Judge` 与 `BoundaryOK` 结果在 RS 线的 #899，执行域是封闭的 REF 模型（全部执行正确），只检验误拒风险。尚未接到最终接口。

## 四十六、F317：v0.2 冻结清单、可靠性定理、未覆盖范围与剩余前提（交用户决定是否冻结）

**冻结清单**

| 项 | 状态 | 依据 |
|---|---|---|
| 目标身份（V-C10，F302） | 已接入；hop A 两个方向 `Full vfull2` | `UTargetRT2.two_slashes_safe`，`UFinalI.FDone.fd_targets` |
| 允许的响应转换（V-C13，F313） | 用户已批准；进入两跳判定器 | `UConvR5.J21r`、`host_cases`、`maxf_cases`、`pauth_cases` |
| 长度证据（F296–F299、F307–F309） | 已做 | `UObsC`、`UObsCE.ok_rep` |
| 请求边界（BoundaryOK，F312） | 已接入，SD-TR 正式参考规约 | `UFinalB.bound_final`、`wrong_end_viol`；`TRLateHcc.bound_bit_on` |
| 观察缺口：宣告结束后的多读 | **已处置**：最终观察增加读方标志 `of_late`，一位既充分（`bound_final`）又必要（`TRLateHcc.same_seen`、`no_judge`）；RT 上恒假（`real_not_late`） | 用户 12:43 裁决：冻结等这一项明确处置 |
| 部分、未消费、在途（F301、F304） | 统一接口中以封闭字段处理 | `UFinalI.rest_gap`，`TRConsumeHcc.sealed_runs` |
| 冲突分类（F314） | 归属、转换、单跳、边界四类 | `UFinalI.fconf_old`、`fconf_vc13`、`UFinalK` |
| 21 项历史回归（F315） | 两跳单元与一跳单元都保持违反，类别标明 | `UFinalR.r_f30` 等、`solo_viol` |
| SD-TR、HS、RT、RS 回归（F316） | SD-TR 21 个执行全部保持；HS 只到单跳类；RS 未接入 | 第四十五节 |

**可靠性定理（最终接口上）**

- 判定互斥：`UFinalI.fverdicts`。
- 违反的含义：`fviol_kind`（四类之一）；各类推出的独立错误见 `UFinalK` 与 `UFinalB`。
- 不放松：`fconf_old`（新的冲突都是 v0.2 原有冲突）；唯一移出的是 V-C13 允许的删除（`fconf_vc13`）。
- Safe 的含义：`fsafe_dsafe`（没有 V-C4 `ConvR` 时，最终 Safe 是 SD-TR 意义下的 `DSafe`，在其域内推出 `Safe`，`UFinal.dsafe_in`）。
- 边界：`bound_final`（`BoundaryOK` 恰当各连接没有边界冲突），`misread_final`（误读必有违反）。

**未覆盖范围与 OPEN**

- 转换类中，V-C13 下的 `ConvR` 只由转换规则判定，没有独立错误解释；归属类中 `Assoc` 同样没有。
- 字段比较：HS 在 #902 证得 `fs_sim` 推不出 `fsame`（差在连续空白的压缩）。用户裁决暂不放宽 HCC-X 的字段比较，由 HS 线查明这种差异在合规执行中是否可达（HS-F280）。OPEN。
- HS 的一跳 Safe 不推出最终 Safe；RS 的 REF 结果尚未接到最终接口。
- `UClose.Unconsumed`、`UV02U.uncons` 仍用 `brc` 作终止依据（已登记，最终判定不依赖它们）。
- 响应边界（`EndAt`，SD-TR-V 的 TR42、TR43）、联合转换的无损分解（TR39–TR41）不在 v0.2 内。

**剩余前提**

- 观察的真实性：`Ended`（读方记录宣告结束的位置）、`of_late` 标志为真当且仅当 `LateOn`、`of_seal` 是独立的终止证据、长度日志来自代理自己的生成（`EvFrom`）。这些由各具体系统证明；RT 上已证（`rt_bound`、`real_not_late`、`rt_sealed`）。
- SD-TR 对应的执行域：RTSys 首轮域，源站总是正确读取完整请求，边界错误的区分能力主要来自 `TRGround`（用户 12:01 的限制）。
- `Judge` 以写出为准（`TRPlace`），选定不等于用户收到。

## 四十七、F316：REF 执行接到最终判定器（`theories/UFinalRS.v`，叠在 #897 上）

RS 线 #899 的 `RSJudge.shows_judge`、`judged_real`：REF 的每个可达执行都有一个 SD-TR 状态，满足 `Judge`、`Right`、`BoundaryOK`。

- `ref_bound_clean`、`ref_all`：在这样的状态上，以 SD-TR 的 `ended_of` 作各连接的 hop B 观察、`lateb_on` 作读方标志，任何最终观察都没有边界冲突；`ref_not_late`：标志在每条连接上为假。`Judge` 推出 `EOK`，后者推出 `LastOpen`，没有其他前提。
- 接不上的部分：最终判定的归属、转换、单跳三类和完整性部分，判定对象是执行的 HCC-X 两跳记录（`UObsD.obsD_of`），它只对 RT 的 desk 定义。REF 没有这样的投影（没有带转发、转送行的两跳记录，没有已开始交付表，没有长度日志），SD-TR 在 REF 上的 `Right` 也没有像 RT 的 `TRBegun.mis_exactly` 那样与 `DMis` 对应。缺的就是 REF 执行到 HCC-X 两跳观察的投影及其忠实性证明。
- REF 的执行全部正确，这只检验误拒风险。

**补登记到 F317 未覆盖范围（来自 SD-TR-V，#903）：** HEAD 由代理自产表示时，`oc_len` 只登记长度，编码与长度是否出自同一份表示判定不了（`TRRep.same_log`、`length_no_judge`）；登记同时带编码即可（`TRRep.joint_exact`）。这是规则允许的情形，不是找到的执行，按缺证据登记，不在冻结前处理。

## 四十八、HCC-X v0.2 冻结声明（用户 13:28 裁决：限定域冻结）

**冻结的内容。** 本次冻结的是 HCC-X v0.2 的定义（`UFinalI` 的观察 `obsF`、四类冲突、`FDone`、判定 `FSafe`/`FViol`/`FGap`/`FIll`；两跳判定器 `UConvR5.J21r`；单跳语义 `UV02`）、判定接口、回归基线（历史违反 21/21 保持 Viol；SD-TR 执行 21/21 判定保持；HS 单跳部分接入；REF 请求边界部分接入，四组分别登记，不混计），以及已经证明的限定域可靠性结论。**尚未证明完整的跨版本语义充分性。**

**Safe 的可靠性仍需的前提。** 不能无条件宣称 HCC-X v0.2 的 Safe 推出 SD-TR 的 Safe：

- `UFinalI.fsafe_dsafe` 需要 `¬ConvR UV02T.J21q (cut f)`：最终 Safe 推出 `UObsD.DSafe` 只在没有 V-C4 意义下的转发响应变化时成立；V-C13 允许删除三个请求字段后，这一前提不能省；
- `UFinal.dsafe_in` 需要观察在 `TRHcc.FDom` 中有相容执行（`TRObs.Some_`），即只在 SD-TR 首轮域（RTSys：单代理、两跳、前端 H2、上游 H1，源站总是正确读取完整请求）内成立；
- 观察的真实性：`Ended`、`of_late` 当且仅当 `LateOn`、`of_seal` 是独立终止证据、长度日志来自代理自己的生成（`EvFrom`），由各具体系统证明（RT 已证）。

**Viol 的可靠性限制。** 不能宣称所有 Viol 都有独立的通信错误解释。下列两类违反目前只由 HCC-X 自己的规则判定：

- 归属类中的 `Assoc`：判为违反只说明记录违反了 HCC-X 的归属规则，不说明发生了独立定义的通信错误；
- 转换类中 V-C13 下的 `ConvR`：判为违反只说明转发响应不符合 `UConvR4.fwd1r3` 这一转换规则本身，不说明发生了独立定义的通信错误。

因此 v0.2 的 Viol 可靠性声明限于：`DupRelay`、两跳 `Orphan`（`UFinalK.attr_dup`、`attr_orphan`，忠实观察下）、`DMis`（`attr_mis`，SD-TR 域内）、`ConvQ`（`trans_convq`）、长度冲突、单跳类（`UErr`、`UErr3`）与边界类（`UFinalB`）。依赖 `Assoc` 或 V-C13 `ConvR` 的 Viol 不在此声明内。

**未覆盖项与后续归属**

| 未覆盖项 | 后续归属 |
|---|---|
| `fs_sim` 与 `fsame` 的差异（连续空白压缩）：已确认现有证明接口存在信息损失；这一损失是否只源于证明接口、还是反映形式化解析语义允许的实际差异，仍为 OPEN；目前没有合规执行反例 | HS-F280、HS-F283 |
| `Assoc` 的独立错误解释（限制 Viol 可靠性，见上） | SD-TR-V（TR51） |
| V-C13 下 `ConvR` 的独立错误解释（限制 Viol 可靠性，见上） | SD-TR-V（TR52） |
| REF 完整两跳投影 | RS 后续工作（用户裁决暂缓；边界部分已接入，`UFinalRS.ref_all`） |
| 响应结束 `EndAt` | SD-TR-V |
| 事务联合充分性 | SD-TR-V |

另登记（SD-TR-V-A，#903，规则层面结果，尚未证明有满足最终 HCC-X 全部条件的可达错误执行）：自产表示改变编码而缺少编码登记（`TRRep.same_log`、`length_no_judge`）；自产表示沿用旧长度而旧长度不再描述它（`TRRep.old_length`），后者不能概括为编码登记不足。两者归 SD-TR-V（TR50）。

**之后的分工。** HCC-X v0.2 作为冻结的观察判定器和历史评价基线；SD-TR-V 作为独立的事务级参考安全规约，用来评价 HCC-X 的充分性。SD-II 主线进入维护，不开 v0.3。
