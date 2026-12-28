# HS-VI-A 第五轮：HCC-X 的第一条一般安全定理（HS626–HS628）

本轮给出候选的第一条一般安全定理，并把 HCC v1 与 HCC-X 已证的差异整理成完整的对照表，最后列出交给 SD-II 的问题。

## 一、HS626：什么样的连接会被判为安全

前四轮都在算具体执行的裁决。本轮反过来问：**一份记录要长成什么样，候选才会判它安全？**

### 一个方向：写出的每条消息都被完整读到

`NormalDir` 说的是一个方向的两张表就是同一张表：`XOneH1B.br b = XOneH1B.bw b`，没有部分读取，两个记录标志都置位，而且写出区间互不相同。在这样的方向上：

| 结论 | 内容 |
|---|---|
| `normal_dir_rows` | 每次读取的来源就是它自己那一行（`src_of_nodup`：区间互异时 `XOneH1B.srcof` 找到的正是该下标） |
| `normal_dir_noconflict` | `XOne.DirConflict` 的五支全部不成立：误归属、内容改变、重复、未写、未匹配 |
| `normal_dir_no_boundary`、`normal_dir_no_overlap` | 分界与重叠两条子句不成立 |
| `normal_dir_taken` | 每个写出实例都有一次自己的读取 |
| `normal_dir_keys` | 读出的键集合与写出的键集合相同 |
| `normal_dir_sourced`、`normal_dir_traced`、`normal_dir_full` | 证据里的来源、可追溯与完整三项 |

这里最值得记一笔的是 `src_of_nodup`：候选用**字节区间**作实例身份，所以只要同一方向里两条消息的区间不同，取用关系就是唯一的。区间互异本身由良构性的区间排序给出，不是额外假设。

### 两个方向合起来

`NormalObs` 在两个 `NormalDir` 之上，加的都是可以逐条核对的条件：没有分量划分、两侧都不是镜像来源、响应方向的键都是请求方向的键、同一个键不会有两行响应（`Konce`）、四张生命周期表每一项都是 `Ended` 且覆盖每个键、每个交换都有终局响应、写出视图完整、响应视图带方法。

**`normal_safe`：良构 ＋ `NormalObs` ⟹ `XOneH1B.HSafe`。** 连带 `normal_not_viol`、`normal_not_gap`。

**适用域要写明**（按 SD-II 的 V-12 要求）：「同一个键不会有两行响应」这一条，覆盖的是**只有终局响应的交换**。带 100-continue 或 103 的交换，同一个键下会有多行响应记录，不满足 `NormalObs`，本定理不覆盖；那种情形该怎么判是 V-12，留待 v0.2。同样，除了条款豁免的那一条终止性 408 之外的连接级响应也在域外（V-13，维持现判）。

这是候选的第一条一般安全定理：它不针对某条执行，任何记录长成这样的执行都适用，不限于 HF 的执行。

### 这条定理不是空真

`one_obs` 是一份具体观察：一个交换，请求视图取 `HSOne.qvf`，响应视图取 `HSXViews.rsp_hv_known` 从 HF 的 200（`HFDuplexEx.ok3_r`）造。`one_obs_wf` 与 `one_obs_normal` 给出良构与 `NormalObs`，于是 `one_obs_safe`。

**但要说清楚它还差什么**：`one_obs` 是按 HF 的记录手工装配的，不是从一条运行投影出来的。`NormalDir` 要求两端的表相同，而「两端的表确实相同」正是两端一致那一步，要由 `HSJoint.conn_read_at` 从运行证出来——HS611–HS615 的 `HSXObs.srv_reads_of_run` 已经走通了服务器读取那一侧，客户端归档那一侧还没有。所以目前的状态是：

| 命题 | 状态 |
|---|---|
| 记录长成 `NormalObs` 的观察判为 Safe | **已证**（`normal_safe`） |
| 存在满足 `NormalObs` 的观察 | **已证**，保留 `HSOne.TargetDet` 前提（`one_obs_normal`、`one_obs_safe`） |
| 正常的 HF 执行必然产生这样的观察 | **OPEN**，归 HS-VI-B |

第三条才是 `∀e∈Normal_H1, HSafe(π_X(e))` 的完整形式。本轮给出的是它的候选侧一半，执行侧那一半要等两端记录相同的投影定理。我不把这条定理计入「已获得的协议安全保证」，理由和用户在 HS-F251 里讲的一样。

## 二、HS627：HCC v1 与 HCC-X 的完整差异表（已证部分）

| 比较项 | HCC v1 | HCC-X v0.1 | 已证 |
|---|---|---|---|
| 响应视图的字段、正文、尾部字段 | 不带 | 完整性要求带 | `HSXViews.v1_views_not_safe`（取 v1 视图的响应读取永远判不出 Safe） |
| 响应视图的来源 | 连接记录 | HF 的响应记录 | `HSXViews.rsp_hv_known_full`、`rsp_hv_conn_full` |
| 连接级响应的方法 | 不比较 | 只要求有交换号的行带方法 | `HSXViews.rsp_hv_known_meth` |
| 连接级响应的定界 | 不比较 | 两侧必须算出同一个值 | `HSXHead.head_not_hok`、`head_viol`（SD-II 已登记为过强，F256–F260） |
| 写方视图的定界取值 | 不适用 | 只由写方自己的头部与关闭决定 | `HSXViews.bnd_srv`（按 SD-II V-C8 改正） |
| 解释响应所用的方法 | 不约束 | 候选谓词 `MethCons` | `HSXLife.cl_takes_meth_cons`（HS 的记录构造上满足） |
| 误归属的豁免 | 无对应条款 | `XOneH1B.Res408` 十七项条件 | `HSXViews.after_xf_res408` |
| 实例身份 | 交换号 | 字节区间 | `HSXNormal.src_of_nodup`、`HSXObs.src_of_in`／`src_of_written` |
| 部分读取 | 不单独处理 | 完成性要求没有部分读取 | `HSXLife.part_q_gap`、`part_r_gap` |
| 协议切换 | 101 路线已关闭 | 定界证据缺失：在给定的切换读取条件下 Safe 不成立，满足良构与无冲突时判 Gap | `HSXLife.switch_101_no_bnd`、`switch_take_not_complete`、`switch_take_not_safe`、`switch_take_gap` |
| 跨方向事件顺序 | 不记 | 也不记（SD-II 登记为 V-11） | 见 HS625 第二节 |
| 目标身份已定 | 请求视图完整性要求 | 同一项，未加码 | `HSXNormal.hq_full`（经 `HSXViews.hq_full`） |
| HS516 那条执行的裁决 | Safe | Safe | `HSXViews.after_xf_safe` |
| 同一执行换成 HEAD | 未算 | Viol（定界过强） | `HSXHead.head_viol` |

一句话总结这张表：**HCC-X 比 HCC v1 多要的，主要是响应那一侧的内容证据与定界证据；多给的，是用字节区间作实例身份，以及连接级响应的例外条款。目前唯一一处多要过头的，就是连接级响应的定界一致。**

## 三、HS628：交给 SD-II 的问题清单

| 编号 | 问题 | 状态 |
|---|---|---|
| 1 | 连接级响应的定界比较过强 | SD-II 已裁决，F256–F260，候选在做 |
| 2 | 写方视图的定界该携带什么值 | SD-II 已在 V-C8 定规则，本线已按规则改正 |
| 3 | 解释响应所用的方法与该事务请求的方法一致（F263） | HS 的记录构造上满足，已核对 |
| 4 | 跨方向事件顺序不可表达 | SD-II 已登记为 V-11，留待 v0.2 接口，与 HFX30 一起设计 |
| 5 | **同一个键的多条响应**：`XOneH1B.ExtraFinal` 只禁止两次终局读取，但候选没有说一个交换可以有多少条中间响应，也没有说中间响应与终局响应的顺序 | SD-II 已登记为 **V-12**，本阶段接受本线的假设，要求写明适用域（已写明），v0.2 方向交用户裁决 |
| 6 | **连接级响应可以有几条**：`XOneH1B.Res408` 只给了一条终止性 408 的例外；一条连接上若出现两条无交换号的响应，候选目前一律判误归属 | SD-II 已登记为 **V-13**，维持现判；要放开需先有执行见证说明那是合法通信 |

第 5 条是本轮证 `normal_safe` 时冒出来的：为了排除 `ExtraFinal`，我不得不假设同一个键不会有两行响应（`Konce`）。对只有终局响应的正常交换这是对的，但带 100-continue 或 103 的交换会有多行同键响应，那时这条假设就不成立，而候选并没有给出该怎么判。SD-II 已按 V-12 接受本阶段的假设，并要求在定理陈述与报告里写明适用域——第一节末尾已写明。

第 6 条 SD-II 维持现判（V-13），理由是用户对 V-C8 的裁决只放开终止性 408 那一条；要放开需先有执行见证说明「先一条连接级错误、再一条终止性 408」是合法通信。**本线目前没有这样的执行**：HF 的连接级响应见证只有空闲超时那一条 408（`HFMultiEx.idle_crosses`、`idle_shut`），造第二条非终止的连接级响应需要新的服务器行为，不在本阶段范围内。

## HS-F261 整改：本轮成果的归类

按评审，这一轮的结论分三层归档，不混着讲。

| 命题 | 状态 |
|---|---|
| 满足 `NormalObs` 的良构观察判 `XOneH1B.HSafe` | **已证**（`normal_safe`） |
| 存在满足条件的手工观察 | **已证**，保留 `HSOne.TargetDet` 前提（`one_obs_normal`、`one_obs_safe`） |
| 正常 HF 执行必然产生这样的观察 | **OPEN** |

两点说明。

**`NormalDir` 已经要求读写两表相等**，而这恰好承担了协议执行里相当重要的一部分一致性义务，所以第一条不能读成「协议保证了这一点」。它说的是：**如果**记录长成这个样子，候选就判 Safe。

**`one_obs_safe` 不是第二条真实 HF 执行见证**。它是「存在满足条件的观察」这一层的见证，观察是按 HF 的记录手工装配的。本线真实执行的见证是 `HSXViews.after_xf_safe` 与 `HSXHead.head_viol`，而按 HS-F260，连那两条也只是「可达执行＋在它末状态上手工装配的观察」。

**`src_of_nodup` 归为区间身份构造的条件正确性**：它说的是在同一方向上写出区间互异时 `XOneH1B.srcof` 返回取用者自己那一行。HF 执行的记录是否满足这个区间性质，本轮没有证明，需要另外证。

## 每个执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
（下表的 `π_X(e)` 目前取的是**可达执行末状态上手工装配的观察构造**，见 HS-F260。）

| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXViews.after_xf_safe`（真实执行）、`HSXNormal.one_obs_safe`（一般定理的实例，手工装配的观察，**不是第二条真实执行见证**） |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据（`HSXLife.part_q_gap`、`part_r_gap`），还没有落在判据上的具体执行 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。本轮没有触碰 HCC v1 的任何文件。

## 四个问题

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

一条，而且是**条件正确性**，不是协议自身的新保证（HS-F261）：`src_of_nodup` 说的是同一方向上写出区间互异时取用关系唯一；HF 执行的记录是否满足所需的区间互异性质，本轮没有证明，需要另外证。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

在 `NormalObs` 这个形状上，候选的全部冲突子句与全部完成性要求一次性消除——这正是 `normal_safe`。剩下的义务整体搬到了执行侧：要证明一条正常的 HF 执行投影出来的记录确实两端相同。

**3. 是否改变了某个执行域上的 YES、NO 或 OPEN？**

没有改变判定。`one_obs_safe` 是「存在满足条件的观察」这一层的手工见证，**不是第二条真实执行依据**（HS-F261）。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

两项新提，都交 SD-II：同一个键的多条响应（中间响应的数量与顺序）、一条连接上能有几条连接级响应。详见第三节第 5、6 条。

## 本轮的定理

`theories/HSXNormal.v`（新建）：`src_of_nodup`、`NormalDir`、`normal_dir_rows`、`normal_dir_writes`、`normal_dir_noconflict`、`normal_dir_no_boundary`、`normal_dir_no_overlap`、`normal_dir_taken`、`normal_dir_take_of`、`normal_dir_keys`、`normal_dir_sourced`、`normal_dir_traced`、`normal_dir_full`、`AllEnded`、`Covers`、`all_ended_closed`、`all_ended_no_endconflict`、`NormalObs`、`normal_no_conflict`、`normal_complete`、`normal_safe`、`normal_not_viol`、`normal_not_gap`、`one_dirq_normal`、`one_dirr_normal`、`one_obs_wf`、`one_obs_keys`、`one_obs_normal`、`one_obs_safe`。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXHead HSXLife HSXNormal HSXObs HSXViews = 2238 -->
