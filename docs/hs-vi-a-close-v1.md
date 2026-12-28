# HS-VI-A 第三轮：这条执行的 HCC-X 裁决，以及两侧定界不一致的真实见证（HS621–HS624）

本轮做完两件事。第一，把 HS619 那条真实执行在 HCC-X v0.1 下的裁决算到底：**Safe**。第二，按 SD-II 的 V-C8 裁决，改正服务器视图的定界取值，并从 HF 的模型里造出一条真实执行，两侧对同一条连接级 408 形成同一段字节、同一组字段、同一具空正文、同一个关闭，却用不同的规则得出不同的定界值——**这条执行在冻结的 v0.1 下判为 Viol**。

HS625 的生命周期回归（提前响应、请求未发完、响应未读完、连接关闭、消息放弃、协议切换）不在本轮，下一轮继续。

## 一、HS621：去掉被例外豁免的那次读取之后，观察仍然一致

`XOneH1B.res408_consistent` 把裁决转到 `XOneH1B.strip` 留下的那份观察上：客户端最后一次读取被去掉，其余原样保留。在这条执行上，那份观察两个方向各剩一次读取，各自取用的都是本交换写出的实例。

`after_xf_noconflict` 逐条排除了 `XOneH1B.HConflict0` 的六支：

| 子句 | 为什么不成立 |
|---|---|
| 请求方向的 `XOne.DirConflict` | 唯一那次读取来源指向写出行 0，键相同、视图相同（`XOneH1B.hok_refl`），没有重复、未写、未匹配 |
| 响应方向的 `XOne.DirConflict` | 去掉 408 那次之后只剩 200 那次，来源指向写出行 0，两侧视图经 `after_cmeth` 相同 |
| `XOne.Orphan` | 响应方向写出的键是 `[0]`，请求方向读出的键也是 `[0]`；反向同理 |
| `XOne.ExtraFinal` | 只剩一次终局读取 |
| 两条 `XOne.EndConflict` | 四张生命周期表上出现的状态只有 `Ended` |
| `XOneH1B.Boundary`、`XOneH1B.Overlap`、`XOneH1B.CompConflict` | 每次读取的区间都在写出区间表里，没有部分读取，没有分量划分 |

于是 `after_xf_consistent`：这条执行不被判为违规，而且不是因为例外条款挡住了什么别的冲突——它本来就只有那一处归属。

## 二、HS622：记录完整

`after_xf_complete` 给出 `XOneH1B.HComplete` 的三部分：

- `XOne.Evidence` 的九项。`XOne.Full` 的两侧由 HF 自己的记录兑现（`rsp_hv_known_full`、`rsp_hv_conn_full`，请求侧 `hq_full` 把 HCC v1 的 `RField5.qfull` 搬到 `XOneH1B.hfull`）。
- `XOneH1B.MethFull`。有交换号的响应行都带方法，连接级那一行没有键，不受要求。
- `XOneH1B.HFinished`。两个交换的客户端生命周期都闭合；交换 0 服务器侧也闭合；交换 1 服务器从未读到，由 408 条款（`after_xf_res408`）结清。`XOneH1B.TakenQ`、`XOneH1B.TakenR` 与「每个 `Ended` 的交换都有一次终局读取」都成立。

唯一执行本身不结清的前提是请求视图的完整性，也就是 HS474 的目标身份已定（`HSOne.TargetDet`）。这正是 HCC v1 一直带着的同一项条件，**不是 HCC-X 新增的义务**。

## 三、HS623：裁决

`after_xf_safe`：良构、一致、完整，所以 `XOneH1B.HSafe`。连带 `after_xf_not_viol`、`after_xf_not_gap`。

这是 HCC-X v0.1 下第一条被判为 Safe 的真实 HTTP/1.1 执行，而且判 Safe 的关键一步是 408 条款：客户端把一条**不是为任何交换生成的**响应归档在请求 1 名下，候选照实记为一次误归属（`after_xf_misattr`），再由条款豁免。

## 四、HS624：服务器视图的定界取值，以及两侧定界不一致的真实执行

### 先改正一处

SD-II 的 V-C8 定了规则：写方视图的定界是写方自己的事实，由它写出的头部与它自己的关闭决定，不依赖任何请求方法。原来的 `rsp_hv_conn` 在「既没有 `Content-Length` 也不分块」的情形下恒报 `Len n`，那是视图函数写死的值，不是执行事实。现在改为 `bnd_srv`：分块记 `Chunked`，带 `Content-Length` 记 `Len n`，两者都没有、靠关闭结束记 `ToClose`。这条执行上那条 408 带 `Content-Length: 0`，所以取值不变，前两节的证明不受影响。

### 再造一条执行

`head_run`：HS516 那条执行，只改一处——客户端流水线上的**第二个请求是 HEAD**。服务器在它到达之前就超时，照旧写出连接级 408（`Content-Length: 0`、`connection: close`）并关闭，客户端照旧把它归档在请求 1 名下。这是 HF 自己的联合步进关系上的一条真实执行，不是构造出来的观察。

两侧由此形成的定界：

| | 服务器 | 客户端 |
|---|---|---|
| 依据 | 自己写出的 `Content-Length: 0` | 待答请求的方法 HEAD，RFC 9112 §6.3 第 1 条 |
| 定界值 | `Len 0`（`head_srv_bnd`） | `NoBody`（`head_cl_bnd`） |
| 字节区间 | 整条 408 | 整条 408（相同） |
| 字段、正文、尾部字段、关闭 | 相同 | 相同 |

`head_agree_but_bnd` 把这件事证严格：在 `XOneH1B.hok` 的十项比较里，除 `h1bd` 之外的九项全部成立（`hok_conn` 是 HS 这边对 SD-II 已批准放松的本地镜像，候选本身归 SD-II）。`head_not_hok` 则给出第十项不成立。

### 冻结版的裁决

`XOneH1B.Res408` 要求两侧视图在 `hok` 下一致，所以在这条执行上条款**不适用**（`head_no_res408`，对任何 k 都不适用）。客户端那次归档于是只剩一次没有任何豁免的误归属（`head_misattr`），`head_conflict` 给出 `XOneH1B.HConflict`，`head_viol` 给出 `XOneH1B.HViol`，`head_not_safe` 给出 `~ XOneH1B.HSafe`。

**同一套协议行为，只因为客户端待答的请求从 GET 换成 HEAD，裁决就从 Safe 变成 Viol，而两侧读到的字节、字段、正文与关闭完全一样。** 这就是 SD-II 在 F257 里要的「只有定界方法不同」的形状，现在它有一条真实执行作见证，不必用抽象观察。

### 放宽版的完整裁决归 SD-II（HS-F259 整改）

按评审，这里把证了什么、没证什么分清楚。**已证**：十项比较里除 `h1bd` 外的九项成立（`head_agree_but_bnd`）、`XOneH1B.hok` 不成立（`head_not_hok`）、408 条款因此不适用（`head_no_res408`，对任何 k）、冻结版的裁决是 `XOneH1B.HViol`（`head_viol`、`head_not_safe`）。**未证**：放宽后这条执行的 `HSafe`。`hok_conn` 只是 HS 这边为指明冻结版卡在哪一项而写的本地镜像，不是候选本身；候选定义在 SD-II 的 `theories/UViewC.v`（`Res408C`、`HConflictC`、`HCompleteC`、`HSafeC`、`HViolC`，#850 已合入 main），放宽后的完整裁决由 SD-II 的 F260 在这条同一执行上给出，HS 不重复构造候选。

### HS-F260 整改：真实执行与这份观察的对应

`head_run` 从 `exists m, STRun …(bk8, as7 m)` 改成具体运行 `STRun cl2 origin_idle l_after (bk8, as7 [])`（空输入时的空标记，`HSAfter.answers_nil`），正好是 `head_xf` 所用的末状态。

| 评审要求 | 本轮给出的 |
|---|---|
| 运行中的 `m` 对所提取的记录没有影响，或提供对应的具体运行 | 给出具体运行（`head_run`） |
| 手工提供的响应列表与实际执行记录一致 | `head_said`（响应来自服务器自己的 `s_said`）、`head_out`（手工给的两段文本拼起来就是写出的字节 `s_out`）、`HSXViews.after_ok3_octets`／`HSXViews.after_t408_octets`（每段文本是对应响应的八位组形式） |
| 完整性标志有对应的执行事实依据 | `head_buffers`：客户端该写的都写完了、该读的都读完了，服务器把到达的字节都读完了，`s_all (as7 []) = gu`——HEAD 的字节始终没有到达服务器，这正是服务器算 408 分界时没有方法的原因。但标志仍是观察自己声明的字段，这只说明执行与所声明的值一致 |

所以本轮的定位按评审的措辞保留限定：**可达执行＋在它末状态上手工装配的观察**，不是统一执行投影上的存在性。坐标按 SD-II 的 V-15 取原始通信字节（请求区间切 `c_out`，响应区间取 `head_out` 认定的写出字节）。

## 五、HCC v1 与 HCC-X 的差异（累计已证）

| 比较项 | HCC v1 | HCC-X v0.1 | 已证 |
|---|---|---|---|
| 响应视图的字段、正文、尾部字段 | 不带 | 完整性要求带 | `v1_views_not_safe` |
| 响应视图的来源 | 连接记录 | HF 的响应记录 | `rsp_hv_known_full` |
| 连接级响应的方法 | 不比较 | 只要求有交换号的行带方法 | `rsp_hv_known_meth` |
| 误归属的豁免 | 无对应条款 | `XOneH1B.Res408` 十七项条件 | `after_xf_res408` |
| 连接级响应的定界 | 不比较 | 两侧必须算出同一个值 | `head_not_hok`（冻结版判 Viol） |
| 这条执行的裁决 | Safe（HS516 冻结表） | Safe | `after_xf_safe` |
| 换成 HEAD 之后的裁决 | 未算 | Viol | `head_viol` |

## 每个执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `head_viol`：域内有一条真实执行判为 Viol（原因是定界规则不同，不是通信失步） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `after_xf_safe`（条件：`HSOne.TargetDet`，与 HCC v1 同一项） |
| `∃e, HGap(π_X(e))` | **OPEN** | `after_x1` 已知 `~HSafe`，但还要排除 `HConflict` 才能定为 Gap，归 HS625 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。本轮没有触碰 HCC v1 的任何文件。

## 四个问题

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

两条。其一，HS516 那条执行的记录满足候选要的全部证据与完成性，而完成性里唯一执行不自带的前提，是 HCC v1 也带着的目标身份已定。其二，HTTP/1.1 的响应定界规则**本身**允许两端对同一条消息得出不同的定界值：服务器写连接级响应时没有方法，客户端按 §6.3 第 1 条按 HEAD 判定无正文，两者都合规，两者形成的字节边界相同。`head_run` 把这件事放在一条真实执行上。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

`XOneH1B.HConflict0 (strip o)`、`XOne.Evidence` 全部九项、`XOneH1B.MethFull`、`XOneH1B.HFinished`——这条执行上全部由执行本身结清。换句话说，HCC-X 在这条执行上只剩一项外部条件（目标身份已定）。

**3. 是否改变了某个执行域上的 YES、NO 或 OPEN？**

改了两处。`∃e, HSafe` 从 OPEN 变成 YES。`∀e, HSafe` 与 `∀e, ¬HViol` 从 OPEN 变成 NO，但要注意这个 NO 的性质：它来自候选的一项过强约束，不是协议上的失步，SD-II 已登记为定义缺口并批准修订。候选落地后这两项很可能回到 OPEN。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

就是上面那条，SD-II 已在 V-C8 裁决并开出 F256–F260。本轮按裁决改正了服务器视图的定界取值，并交付了 F257 要的真实执行。F260 等候选落地。

## 本轮的定理

`theories/HSXViews.v`（新增）：`bnd_srv`、`hq_full`、`after_xf_hq_bw`、`after_xf_hq_br`、`after_xf_states`、`strip_after_rsp`、`strip_after_rsp_w`、`after_xf_rqs_r`、`after_xf_rqs_w`、`lookup_all_ended`、`strip_after_br`、`after_xf_noconflict`、`after_xf_consistent`、`after_xf_rsp_r`、`after_xf_rsp_w`、`after_xf_rqs`、`after_xf_rsp`、`after_xf_keys`、`after_xf_complete`、`after_xf_safe`、`after_xf_not_viol`、`after_xf_not_gap`。

HS-F259／F260 整改新增：`theories/HSAfter.v` 的 `answers_nil`（`after_run` 改成具体运行），`theories/HSXViews.v` 的 `after_said`、`after_out`、`after_ok3_octets`、`after_t408_octets`、`after_buffers`，`theories/HSXHead.v` 的 `head_said`、`head_out`、`head_buffers`。

`theories/HSXHead.v`（新建）：`head_run`、`head_cl_bnd`、`head_srv_bnd`、`head_sent`、`head_hq_bw`、`head_hq_br`、`head_br`、`head_bw`、`head_cmeth`、`head_states`、`head_xf_wf`、`head_agree_but_bnd`、`head_not_hok`、`tail_of_two`、`head_no_res408`、`head_misattr`、`head_conflict`、`head_viol`、`head_not_safe`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXHead HSXObs HSXViews = 2198 -->
