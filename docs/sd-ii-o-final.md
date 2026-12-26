# SD-II-O-FINAL：HF 对应收尾与 DCore v0.3 候选条款建议

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本阶段按项目负责人的阶段安排执行 O-F1 至 O-F4 共 20 项，并遵守 #716 复审给出的 DCore v0.3 默认选型与三条不可妥协的要求。登记是 `evidence/sd-ii-o/final.json`。本阶段新增的 Rocq 结果只有 `theories/SOFour.v`（O-O3-2，按新定位登记），其余为汇总与条款建议。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** 给出了作用于同一条 HF 执行的候选结构（第 5 节）：请求来源 `SOWrite.JR1e`、消息语义 `R3h`（经一条执行到观察的映射 α）、响应归属 `SOResp.InstAttribRV`，三者共享同一个客户端记录 `k`、同一个服务器状态 `s` 和同一次运行的两套标签。每个条款的输入、已证明的 HF 接口和缺口都已列出。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 把 `Keeps`、`BodyAgrees`、`reads` 分别定位为客户端协议义务、服务器协议义务和观察限制，不写入 DCore 的执行域（第 2.3 节）；明确了连接终止后响应归属的适用边界（O-O2-1，第 2.2 节）。
3. **本轮新增或保留了哪些严格历史解释？** 没有新增；PH-01、09、23、40 的严格对应与 PH-42 的条件性对应保持原状，统计不变（第 6 节）。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 没有阻塞 RC 的项。O-O2-1 的边界已明确（第 2.2 节）；SD356 的接口与限制、SD358 的准入条件已明确（第 3、4 节）。非阻塞项见第 7 节。
5. **下一轮是否可以进入下一个阶段？** 可以进入 SD-II-RC。RC 的第一项工作是把第 5 节的结构写成正式的 Rocq 定义（统一执行域、α、DCore v0.3 谓词与违反定义）。

## 1. O-F1：请求方向收尾（第 1–5 项）

### 1.1 四个请求来源性质的实际语义（第 1 项）

| 性质 | 输入 | 实际语义 | 已证明的适用范围 | 依据 |
| --- | --- | --- | --- | --- |
| `R1p w r` | 写方区间 `w`、读方区间 `r` | 提交来源：写方区间互不重叠，读方第 $j$ 次读取从第 $j$ 条消息的起点开始，除最后一次外读满 | 抽象轨迹；`R1Exact ⇒ R1p` | `SMCore.R1p`、`SMCore.r1x_r1p` |
| `R1t w r cl` | 同上加关闭标记 | `R1p`，每次读取非空，最后一次读取只有在读方关闭连接时才可以不读满 | 抽象轨迹；提前响应后关闭（SD-II-M 命题 A） | `SMCore.R1t`、`SMCore.core02t_02` |
| `R1d w r n` | 同上加服务器读取的结束方式 | `R1t`，关闭标记取自 HF 服务器读取的结束方式 | 抽象轨迹，经 `HFServerRead.next` 对应 | `SNSource.R1d`、`SNSource.r1d_hist` |
| `R1e w l` | 写方区间、HF 服务器事件轨迹 | `R1p w (msgs l)`：读方区间取自服务器在 HF 运行中处理的消息 | HF 服务器运行（`TRun`）；放弃与排出不算作消息 | `SOEvent.R1e`、`SOEvent.r1e_embed`、`SOEvent.msgs_wf` |

### 1.2 HF 中的提交、读取、消费与放弃（第 2 项）

（F122）登记、确定文本与实际写出是三个不同的观察：`WSpans` 描述的是已确定文本中的区间，不是实际写出的字节。

| 事件 | HF 中的对象 | 状态 |
| --- | --- | --- |
| 登记（客户端） | `c_sent k`：已登记的请求 | HF 客户端状态 |
| 确定文本 | `SOWrite.ctext k = c_out k ++ c_left k`：已确定的请求文本，包含尚未写出的字节 | 定义 |
| 消息区间 | `SOWrite.WSpans 0 (c_sent k) (ctext k) w`：已确定文本中的消息区间 | 已证明存在且唯一（`SOWrite.client_wspans`、`SOWrite.wspans_unique`） |
| 实际写出 | `c_out k`：客户端实际写出的字节 | `SOWrite.registered_unwritten`：请求已登记、区间已确定、`c_out` 为空的合法状态 |
| 服务器收到 | `s_all s`：服务器实际收到的字节，`HFConn.J_server` 要求它是 `c_out k` 的前缀 | HF 联合步骤 |
| 读取与消费（服务器） | `SOEvent.msgs l`：服务器事件轨迹中被当作消息处理的区间 | 已证明连续、非空（`SOEvent.msgs_wf`），与日志条目对应（`SOEvent.took_span`、`SOEvent.refused_span`） |
| 放弃与排出 | `EvPass`、`EvQuiet`、Idled 条目（区间为空，`SOEvent.idled_span`） | 不进入 `msgs`，所以不影响 `R1e` |
| 提前响应 | `EvEarly`（`SOEarly.early_event`） | 已在 HF 见证上检验 |

### 1.3 拒绝、排出与提前终止的判定（第 3 项）

SD-II-M 与 SD-II-O 第一轮的四个正常对照（`SOCtl.ctl_pipeline`、`ctl_drain`、`ctl_early`、`ctl_idle`）上 `R1e` 都成立，没有发现不合理的安全判定。已知限制：拒绝后不读完消息即关闭的情形由 `R1t` 的关闭标记处理，`R1e` 依靠 `msgs` 不收录被放弃的部分；`R1_drop`（提前最终响应之后放弃请求）的显式事件未做（O-O2-4，非阻塞）。

### 1.4 HF 直接给出的信息与外部假设（第 4 项）

- **HF 直接给出：** 已登记请求（`c_sent`）、已确定文本中的消息区间（`WSpans`）、实际写出（`c_out`）与服务器收到的字节（`s_all`）、服务器事件轨迹与消息区间（`TRun`、`msgs`）、日志条目、响应组与其文本（`vgroups`、`Replies`）、客户端记录（`c_got`、`jlab` 记录）。
- **仍依赖外部：** `R1e` 在每条联合运行上成立的协议定理（O-O1-1，由 HS 主导，开放）；多跳执行中“下一条线路的写方观察就是代理写出的消息”（O-SDIIO-1）。

### 1.5 建议（第 5 项）

请求来源采用 `R1e`，输入取自同一条 HF 执行：消息区间 `w` 取自客户端已确定的请求文本（`SOWrite.JR1e k l` 把 `w` 固定为 `WSpans 0 (c_sent k) (ctext k)` 的唯一解；`ctext` 包含尚未写出的字节，`JR1e` 的定义不变），读方由服务器事件轨迹 `l` 给出。`R1p` 作为基础，`R1t`、`R1d` 保留为回归。

## 2. O-F2：响应方向收尾（第 6–11 项）

第 6 项（#716 的整改）已完成并合入。

### 2.1 四个响应归属性质的实际保证（第 9、10 项）

| 性质 | 输入 | 保证 | HF 上的定理 | 定位 |
| --- | --- | --- | --- | --- |
| `R7p x` | 抽象轨迹 `jexec` | 客户端第 $r$ 次读取对应的请求编号等于实际产生者 | 抽象；`SNSource.r7p_of_parts` | 保留对应成果（DCore v0.2 的条款） |
| `InstAttribV` | HF `k s l` | 记录落在所属完整组的文本内，组的来源正确 | `SORead.inst_attrib_v`（`Steady`） | 弱性质、回归对照 |
| `InstAttribR` | HF `k s l` | 每条记录恰好是所属组中某一条响应的文本 | `SOResp.inst_attrib_r`（`Steady`） | 弱性质、回归对照 |
| `InstAttribRV` | HF `k s l` | 每个完整组共享一组见证（登记的请求、起点、组文本、来源），组内第 $n$ 条记录是第 $n$ 条响应的文本，记录数等于组长 | `SONs.local_obligations_rv`（`KTRun ∧ BodyAgrees ∧ reads`，不用 `Steady`） | **联合候选采用** |

联合候选采用 `InstAttribRV`（第 10 项）。它蕴含 `InstAttribV` 与 `InstAttribR`（`SOResp.rv_v`、`SOResp.rv_r`）。

### 2.2 连接终止与未完成组的语义边界（第 7、8 项）

| 情形 | 是否在 `InstAttribRV` 的范围内 | 说明 |
| --- | --- | --- |
| 完整响应组（$i <$ `c_owner`），客户端仍在读取 | 是 | `local_obligations_rv` |
| 未完成响应组（$i =$ `c_owner`，客户端已读了其中的临时响应） | 否（候选只约束完整组） | 已读部分由 `HFMulti.XInv` 的 `IText` 描述（`SONs.jrunk_xinv`），但没有进入候选 |
| 提前响应组（`pre_final`） | 是，作为来源的第二分支 | `SOResp.InstAttribRV` 的 `PreWell` 分支 |
| 以关闭结束的组（`Wrote … true`，`ByClose`） | 否 | `GTexts` 只收以自身结束的组；O-O2-1 |
| 客户端读完后关闭（`MClosed`、`MSwitched`），之后的状态 | 否：`reads` 是观察限制 | 例：`HFMultiEx.idle_crosses` 读完 408 后关闭 |
| 连接级响应（Idled 408、拒绝） | 是，只要组以自身结束且客户端仍在读取 | 来源是 Idled 或 Refused 条目（SD357-B） |

**O-O2-1 的适用边界（阻塞项已解除）：** DCore v0.3 的响应归属条款只对“客户端仍在读取时已完整、以自身结束的组”作出判断。对另外三类（未完成组、以关闭结束的组、客户端关闭后的状态），候选**不作判断**，按第三条要求登记为判断缺口：既不判为安全，也不计为违反。RC 需要在违反定义里显式排除这三类，而不是把它们并入成立。

### 2.3 条件的定位（第 11 项）

| 条件 | 定位 | 进入 DCore 的方式 |
| --- | --- | --- |
| `HSIdle.Keeps` | 客户端协议义务（HS303） | 不进入执行域；只作为协议安全定理的前提 |
| `HSIdle.BodyAgrees` | 服务器协议义务（HS304）；HS #714：修正后的协议域不能普遍推出 | 不进入执行域；只作为协议安全定理的前提 |
| `reads` | 观察限制 | 进入适用范围：候选只对客户端仍在读取时的完整组作判断 |
| `Steady` | 已不需要（#716） | 不进入 |
| `Framings` | 与 `BodyAgrees` 等价（`HSIdle.framings_body_rule`） | 同 `BodyAgrees` |
| 完整组（$i <$ `c_owner`） | 观察限制 | 进入适用范围 |

这满足第二条要求：DCore 的执行域不预先要求 `Keeps` 与 `BodyAgrees`，违反了它们的执行仍然会被评价，`InstAttribRV` 可以在其上不成立。`SOFour.rv_violation_drift`（O-O3-2）说明：在不预设 `Keeps` 的带标签运行 `SOFour.JTr` 上，`BodyAgrees` 与 `reads` 成立而 `InstAttribRV` 不成立时，不可能每一步客户端步骤都不漂移（`HSIdle.Drifts`）。这是违反方向的独立解释，按新定位登记为“有明确用途时完成”：它已经闭合，非空见证未构造。

### 2.4 `SOFour.v`（O-O3-2，按新定位登记）

| 名称 | 内容 |
| --- | --- |
| `SOFour.JTr` | 带每步状态对的联合运行，不预设 `Keeps` |
| `SOFour.jtr_jrun` | 单向投影：`JTr ⇒ HFConn.JRun`（丢掉标签） |
| `SOFour.kt_jtr`、`SOFour.jtr_kt` | 与 `SONs.KTRun` 的往返：`KTRun ⇒ ∃ t, JTr ∧ Forall StepKeeps t`，反向需要每步 `StepKeeps` |
| `SOFour.strun_jtr` | 单向：`STRun ⇒ ∃ t, JTr` |
| `SOFour.jtr_rv` | `JTr ∧ Forall StepKeeps ∧ BodyAgrees ∧ reads ⇒ InstAttribRV` |
| `SOFour.rv_violation_keeps` | RV 违反 ⇒ 不是每步都满足 `StepKeeps` |
| `SOFour.jtr_steps`、`SOFour.not_forall_stable`、`SOFour.stepkeeps_stable` | 辅助引理 |
| `SOFour.rv_violation_drift` | RV 违反 ⇒ ¬¬ 存在一步客户端步骤漂移 |

## 3. O-F3：HTTP 消息语义对应（第 12–15 项，SD356）

### 3.1 `R3h` 的解释（第 12 项）

`SNField.R3h e` 作用于一条多步执行 `e`（每步有一组消息视图 `view e k j` 和来源关系 `src e k j i`）与一个事先确定的改写策略 `P`：

| 分量 | 保护的内容 |
| --- | --- |
| `SourceExists` | 每条转发的消息都有来源 |
| `MethodKept` | 未授权时方法不变 |
| `TargetIntegrity` | 目标按入站形式（`cx`）解释后不变 |
| `FieldIntegrity` | 除 Host 外、角色覆盖的字段在未授权时保持（`FKeep`） |
| `ContentIntegrity` | 未授权时内容不变 |

授权改写按“事先确定的语义策略”处理：`R3h` 只要求未授权的部分保持，不把“授权成立”当作核心安全结论（默认选型）。

### 3.2 接口与限制（第 13–15 项）

- **接口：** `R3h` 需要的输入是同一条执行上的消息视图与来源关系。对一条 HF 连接，α 取两步：第 0 步是客户端登记的请求（`c_sent k`），第 1 步是服务器日志中 `Took` 条目读到的请求，来源关系由区间观察（`WSpans` 与 `msgs`）直接构造，不以 `JR1e` 成立为前提（第 5 节）。目标身份无法确定的情形见第 5 节（F123）。多跳时每一跳是一条 HF 连接，代理写出的消息与下一跳客户端登记的请求相同。
- **O-SDIIO-1（第 13 项）：** 代理重新生成的字段由下一跳承担安全保证，需要证明下一跳存在、角色绑定正确、代理写出的消息对应下一跳的写方观察。本阶段没有证明，登记为非阻塞项，交给 RC 的多跳 α 与 IV。
- **与 HF 合法行为的冲突（第 14 项）：** 已知没有。SD-II-N 的字段与消息语义对照（`R3h` 区分 Host 与连接选项字段，`covered` 依角色）已消除 `R3keep` 的误判；`R3keep` 保留为旧版回归。
- **直接引用 HF 与 SD-II 独立陈述（第 15 项）：** 方法、目标的解析与字段的规范化直接引用 HF（`HFTargetUri`、`HFRequestFields` 等）；“未授权部分保持”的安全陈述由 SD-II 独立给出。

## 4. 执行域的准入条件（SD358）

本节与第 2.2 节合起来回答 SD353（HF 响应对应）在本阶段需要的边界。

DCore v0.3 评价的对象是 HF 的联合运行 `HFConn.JRun`，不加 `Steady`、`Keeps`、`BodyAgrees`。一条执行被准入评价需要：

1. 它是 HF 的联合运行（每一步是 `HFConn.JStep`）；
2. 有它的带标签形式：服务器事件轨迹 `TRun`（由 `HFServerConn` 的运行得到）与联合标签 `SOFour.JTr`（不预设任何义务）；
3. 多跳时，每一跳的 HF 运行，以及跳与跳之间的对应（O-SDIIO-1，未证明时该执行的语义条款只能作出单跳判断）。

HF #709 修订了执行域（请求限制与方法之前的拒绝），HS #714 说明修正后的域上 `BodyAgrees` 不能普遍推出。DCore 不以“修正后的域”为前提，也不以 `BodyAgrees` 为前提；它们只出现在协议安全定理里。

## 5. DCore v0.3 候选条款建议（第 19 项）

对一条准入的 HF 执行 `b = (k, s)`，取它的服务器事件轨迹 `ls` 与联合标签 `lj`（同一次运行），定义

$$
\mathrm{DCore}_{0.3}(b, ls, lj) \;=\; \underbrace{\mathrm{JR1e}(k, ls)}_{\text{请求来源}} \;\land\; \underbrace{\mathrm{R3h}(\alpha(b, ls))}_{\text{消息语义}} \;\land\; \underbrace{\mathrm{InstAttribRV}(k, s, lj)}_{\text{响应归属}}
$$

| 条款 | 共享的对象 | 不可判断时 |
| --- | --- | --- |
| `JR1e k ls` | 客户端记录 `k`（已确定文本中的消息区间）、服务器轨迹 `ls` | 无 |
| `R3h (α (b, ls))` | `k` 的请求、`s` 的日志条目、`ls` 给出的来源 | 多跳对应缺失时只作单跳判断；输入目标身份无法确定（非 `SNTarget.IdentT`）时目标条款不作判断（F123） |
| `InstAttribRV k s lj` | `k`、`s`、`lj` | 未完成组、以关闭结束的组、客户端关闭后：不判断（第 2.2 节） |

- **同一执行（第一条要求，F124：目前是设计要求）：** 三个条款应由同一个 `(k, s)` 与同一次运行的两套标签决定，不另选见证。本 PR 没有在 Rocq 中建立“`ls` 与 `lj` 来自同一条联合执行”的对应：`SOFour.jtr_jrun` 只给出 `JTr` 到 `JRun` 的投影，`TRun` 是服务器单侧的运行。RC 的交付义务是从同一条 HF 联合执行构造 `(k, s, ls, lj, α)`（O-RC-1）。只是最终状态相同的两条运行不能视作同一次执行。
- **α 的来源关系不依赖 `JR1e`（F124）：** `R3h` 所需的来源关系由区间观察（`WSpans` 与 `msgs`）和对应事实直接构造，不以 `JR1e` 成立为前提；否则请求来源违反时语义观察无法构造。
- **目标身份不可判断（F123）：** `SNTarget.TargetIntegrity` 只约束输入目标满足 `SNTarget.IdentT` 的跳，身份无法确定时该蕴含真空成立。RC 接入 `SNTarget.TargetJudged`，把非 `TargetJudged` 的执行的目标条款记为不可判断；`IdentT`（身份可确定）与 `SNTarget.Compliant`（符合规范形式）保持区分；目标条款不可判断时，其他已经能够确定的条款（来源、方法、字段、内容、`JR1e`、`InstAttribRV`）的违反照常计入。冻结前必须完成（O-RC-2）。
- **不提前写入安全保证（第二条要求）：** 执行域只要求 HF 联合运行；`Keeps`、`BodyAgrees` 只出现在 `SONs.local_obligations_rv` 这类协议定理中。
- **保留无法判断的原意（第三条要求）：** 违反定义为三个条款中某一个在其可判断范围内不成立；范围外的情形单独登记为判断缺口。
- **响应侧是否需要第四项：** 暂不增加。`InstAttribRV` 已包含响应实例来源（`Replied`、`PreWell` 分支）。需要 RC 检查的两处遗漏：未完成组（`IText` 已有描述，可考虑加入“已读临时响应是本组前缀”的条款）与跨组边界（O-O1-5，组内覆盖排除已有 `SOResp.rv_one_over_two`）。

## 6. 历史对应（不变）

| 指标 | DCore v0.2 | 本阶段 |
| --- | --- | --- |
| 定义层面覆盖 | 21 | 不变 |
| 严格历史对应（PH-01、09、23、40） | 4 | 不变；PH-40 的跨组对应移交 RC 回归与 P 阶段 |
| 条件性对应（PH-42） | 1 | 不变 |

## 7. O-F4：跨分支交付与遗留义务（第 16–18、20 项）

### 7.1 HS 可直接引用的定理（第 16 项）

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `SONs.local_obligations_rv` | `InstAttribRV k s l` | `SONs.KTRun c d l (k, s)`、`HSIdle.BodyAgrees k s`、`reads k` |
| `SONs.jrunk_rv` | 存在带标签形式，其上 `InstAttribRV` | `HSIdle.JRunK`、`BodyAgrees`、`reads` |
| `SONs.jrunk_xinv` | `HFMulti.XInv` | `HSIdle.JRunK`、`Framings` |
| `SONs.group_src` | 已决定组的来源与位置 | `SRun` |
| `SOResp.rv_v`、`SOResp.rv_r` | `InstAttribRV ⇒ InstAttribV ∧ InstAttribR` | 无 |
| `SOFour.rv_violation_drift` | RV 违反 ⇒ 不可能所有客户端步骤都不漂移 | `SOFour.JTr`、`BodyAgrees`、`reads` |
| `SOEvent.r1e_embed`、`SOEvent.msgs_wf` | `R1e` 与抽象 `R1p` 的对应；消息区间良构 | `TRun` |

HS 要陈述的目标是：对每条准入的 HF 执行，`DCore_{0.3}` 在其可判断范围内成立；请求侧需要 O-O1-1（`JR1e` 在每条联合运行上成立）。

### 7.2 IV 需要的实现证据（第 17 项）

对一个实现（或一对实现组成的两跳），IV 需要分别给出：已登记的请求、已确定的请求文本及其中的消息区间、实际写出的字节（三者可以不同，见第 1.2 节），服务器实际收到的字节、服务器处理的消息区间、日志条目与响应组文本、客户端（或前端）记录的响应及其区间；多跳时还需要代理写出的消息与下一跳登记请求的对应（O-SDIIO-1）。这些正是第 5 节三个条款的输入。

### 7.3 遗留义务（第 18 项）

| 编号 | 内容 | 阻塞 RC |
| --- | --- | --- |
| O-O2-1 | 以关闭结束的组、客户端关闭后的归属：边界已明确（第 2.2 节），证明未做 | 否（边界已明确） |
| O-O1-1 | `JR1e` 在每条联合运行上成立（HS 主导） | 否 |
| O-SDIIO-1 | 多跳中代理重新生成字段的对应 | 否 |
| O-O3-1 | 非 `Steady`、读完 Idled 组且客户端仍在读取的运行：未构造，登记 | 否 |
| O-O3-2 | `SOFour.rv_violation_drift` 已闭合；非空见证未构造 | 否 |
| O-O3-3 | `BodyAgrees` 对 RV 的必要性：暂缓 | 否 |
| O-O3-4 | 多条临时响应后接最终响应的正常对照：纳入 RC 的正常回归 | 否 |
| O-O1-5 | PH-40 跨组对应：移交 RC 回归与 P 阶段 | 否 |
| O-O2-4 | `R1_drop` 的显式事件 | 否 |
| O-O2-7 | `EvAnswer`、带最终响应的 `EvEarly` 与 `vdone` 的计数对应 | 否 |
| O-RC-1 | 从同一条 HF 联合执行构造 `(k, s, ls, lj, α)`（F124） | 否；RC 交付 |
| O-RC-2 | 目标身份不可判断：接入 `TargetJudged`，不屏蔽其他条款的违反（F123） | 否；冻结前完成 |

### 7.4 本阶段结束（第 20 项）

收敛条件逐条核对：请求、响应和消息语义都有明确的候选定义（第 1.5、2.1、3 节）；每个候选定义的输入已说明（第 5 节表格）；已知的重要正常行为误判已修正或限制（第 1.3、3.2 节）；HF 对应的已证明部分与未完成部分已区分（第 7.1、7.3 节）；统一候选没有尚未处理的根本性定义矛盾。本阶段到此停止扩展，下一轮进入 SD-II-RC。
