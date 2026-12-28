# HS-VI-A 第四轮：通信无法继续时，HCC-X 卡在哪一条子句（HS625）

本轮回答一个问题：当一条连接不能继续时，候选的判定由哪一条子句决定？结果都是一般的——每条定理说的是「任何具有这个形状的观察」，所以一条具体执行只要被证明具有那个形状，裁决就跟着定下来。

本轮还顺手回了 SD-II 的 F263。

## 一、六类生命周期

| 类别 | 协议允许什么 | 观察里的形状 | 卡住的子句 | 裁决 |
|---|---|---|---|---|
| 请求未发完 | 客户端可以写出一部分就停下 | 请求方向有部分读取（`XOneH1B.bp` 非 `None`） | `XOneH1B.HFinished` 的最后两项 | 无冲突时 `XOneH1B.HGap`（`part_q_gap`） |
| 响应未读完 | 服务器可以只写出一部分就关闭，客户端也可以只读一部分 | 响应方向有部分读取 | 同上 | 无冲突时 `XOneH1B.HGap`（`part_r_gap`） |
| 对端未读即关闭 | 任一端都可以在对端读取之前关闭 | 写出的请求实例没有任何一次读取取用它 | `XOneH1B.TakenQ` | 非 `HSafe`（`unread_q_not_complete`） |
| 响应写出未被取用 | 服务器写出响应后客户端可以直接走掉 | 写出的响应实例没有读取取用，且连接未声明关闭 | `XOneH1B.TakenR` | 非 `HSafe`（`unread_r_not_complete`） |
| 交换仍在进行 | 连接可以在交换未完时停在那里 | 某个交换的客户端生命周期是 `Going` | `XOne.Closed` | 非 `HSafe`（`going_not_complete`） |
| 协议切换 | RFC 9112 §6.3 第 2 条：101 与 CONNECT 的 2xx 之后不再按 HTTP/1.1 定界 | 读取的视图没有定界值 | `XOne.Full`（经 `XOneH1B.hfull`） | 非 `HSafe`（`switch_take_not_complete`） |

几点要讲清楚。

**部分读取那两类给的是 Gap，不是 Viol。** 这是对的：协议允许写一半停下，候选也没有把它记为冲突，只是说「这条连接的通信义务还没有结清」。RT 与 IV 最近遇到的「合法关闭产生 Gap」正是这个形状。

**「对端未读即关闭」要三个否定前提**：交换没有被中止、服务器侧也没有中止、408 条款不适用。这三条都给足了，定理才成立——换句话说，候选并不是一看到「写了没人读」就判不完整，它先问有没有合法的结清方式。

**协议切换这一类是定界证据缺失，不是冲突。** `HSRview.bnd_of` 在 `KSwitch` 上返回 `None`（`switch_no_bnd`、`switch_101_no_bnd`、`switch_take_not_safe`、`switch_take_gap`），于是从这条响应造的视图不满足 `XOneH1B.hfull`（`switch_not_full`），记录里只要有这样一次读取，这条连接就判不出 Safe（`switch_take_not_complete`）。这与用户在 F256 里关闭 101 路线的裁决一致：**101 不是潜在的 NO，它是一处证据缺口**，顶多 Gap。

按 HS-F262 的整改，这一类的结论精确写成两句：**在给定的切换读取条件下，`XOneH1B.HSafe` 不成立**（`switch_take_not_safe`）；**满足良构与无冲突时判 `XOneH1B.HGap`**（`switch_take_gap`）。完成性不成立本身不是裁决，`XOneH1B.HGap` 还要良构与无冲突两项，所以不写成「协议切换至多 Gap」。

## 二、提前响应：候选看不见

这一类没有定理，而且不是因为还没证。

候选的观察把两个方向记成两张互相独立的区间表：请求方向的区间是请求字节流上的位置，响应方向的区间是响应字节流上的位置。`XOneH1B.HConflict0` 与 `XOneH1B.HComplete` 的每一条子句，都只在同一个方向内部比较区间，没有任何一条把一个方向的区间与另一个方向的区间放在一起。

所以「服务器在读完请求之前就答复」在这份观察里**根本不是一个形状**。它是事件历史上的事实，归 HF-X。HF-X-II 的 `cut_short` 见证正好说明为什么这件事必须分开处理：服务器生成五个字节的正文、只写出三个就关闭，客户端却可以依据关闭合法地读出一条三字节正文的完整响应——生成的完整性、传输的完整性、接收方解析结果的完整性是三件事，而观察只记得住第三件。

这一条应当写进候选的局限，而不是当成待证目标。**SD-II 已裁决**（V-11）：本阶段登记为局限，不在观察里补这项证据，留待 v0.2 的接口项，与 HF-X-III 的生命周期接口（HFX30）一起设计。SD-II 同时指出了一处值得记下的精度问题：提前响应本身不是通信错误（RFC 9110／9112 允许），顺序证据真正有用的地方是**归属**——响应写出时对应请求读到了哪里，决定了这条响应能不能属于那个事务。所以将来要补的形状是「响应写出时对应请求的读取进度」，而不是一个单独的「提前答复」冲突；证据只能来自 HF-X 的联合事件历史，不能由某一方的记录拼出来。

## 三、SD-II 的 F263：解释响应所用的方法

SD-II 登记的 F263 是：v0.1 的 `XOneH1B.HWF` 不约束「解释响应所用的方法」与「该事务请求的方法」一致。

HS 这边的记录天生满足这条一致性：`HSXObs.cmeth` 就是从客户端自己发出的请求表里按读取归档的下标取方法的。`cl_takes_meth_cons` 把这件事证成一般结论——任何一行读取记录，只要它归档在下标 i 上，而客户端发出的第 i 个请求是 q，这行的方法分量就是 q 的方法。`head_meth_cons` 是 HEAD 那条执行上的实例。

所以候选的 `MethCons` 加在 HWF 上不会让 HS 的任何一条执行失去良构性。但请注意，这只说明**HS 构造的记录**满足它；一份不从执行来的抽象观察当然可以违反它，那正是 SD-II 要这条谓词的理由。

## 每个执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXViews.after_xf_safe`（条件：`HSOne.TargetDet`，与 HCC v1 同一项） |
| `∃e, HGap(π_X(e))` | **OPEN** | 本轮给出 Gap 的一般判据（`part_q_gap`、`part_r_gap`），但还没有一条具体执行被证明落在上面 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。本轮没有触碰 HCC v1 的任何文件。

## 四个问题

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

一条：协议切换之后的响应在 HTTP/1.1 的定界规则下没有定界值（`switch_no_bnd`、`switch_101_no_bnd`），这是 RFC 9112 §6.3 第 2 条在形式化里的直接后果。其余结果是候选的性质，不是协议的性质——它们说的是候选的哪一条子句对应哪一种生命周期终止。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

没有消除义务，而是把义务定位了：六类终止各自落在 `HFinished`、`TakenQ`、`TakenR`、`Closed`、`Full` 的哪一项上。这对后面要证一般安全定理有用——要证 `∀e∈Normal_H1, HSafe`，就得先知道哪些形状被排除在 `Normal_H1` 之外。

**3. 是否改变了某个执行域上的 YES、NO 或 OPEN？**

没有。`∃e, HGap` 仍是 OPEN：本轮给了判据，还没给落在判据上的具体执行。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

一项，交 SD-II 与 HF-X：**候选的观察记不住两个方向之间的事件顺序**，所以「提前响应」在候选层面不可表达。SD-II 已裁决为 V-11：本阶段登记为局限，留待 v0.2 接口，与 HFX30 一起设计；真正要补的形状是「响应写出时对应请求的读取进度」，证据来自 HF-X 的联合事件历史。

## 本轮的定理

`theories/HSXLife.v`（新建）：`part_q_not_complete`、`part_r_not_complete`、`part_q_gap`、`part_r_gap`、`unread_q_not_complete`、`unread_r_not_complete`、`going_not_complete`、`switch_no_bnd`、`switch_not_full`、`switch_take_not_complete`、`switch_101_no_bnd`、`switch_take_not_safe`、`switch_take_gap`、`cl_takes_meth_cons`、`head_meth_cons`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXHead HSXLife HSXObs HSXViews = 2213 -->
