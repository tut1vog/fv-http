# SD-II-VI：HCC-X v0.2 整合

**状态：第一步（SD-II-VI-1）待用户验收。** HCC-X v0.1 冻结不变；本阶段只建立整合候选，不应用。不新增评价体系。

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
| RS-P4 | 残缺消息 | V-14、O-RT-3 | 第三步统一处理（`RSRelay.cut_head_apart` 为永久回归） |

**v0.2 回归：`RSStatusEx.lost_unread` 与 `RSStatusEx.lost_answered`。** 两次执行在用户与代理一侧的观察相同，源站事实不同：前者源站没有读到请求，后者源站读完并生成了 200，但响应没有回到代理。v0.1 在 RS 构造的对应历史上分别判 Gap、Safe（`RSStatusEx.unread_gap`、`RSStatusEx.answered_safe`）。回归要求：

1. 在 v0.2 下重新给出两者的裁决，引用的是同一组对应历史；
2. 如果 V-C7 使 `lost_unread` 也判 Safe，必须同时保留两次执行在源站处理事实上的区别（源站读取字节数、是否生成响应）。安全判定相同，不等于业务处理结果相同；
3. 不假设同一执行的所有忠实对应历史裁决唯一（这是 RS-III 的问题）。

这些名字在 #873 中，待其合入后写成 Rocq 回归。
