# HS-V-C：从执行推出 408 例外的条件（HS536–HS542）

**文件**：`theories/HSResolve.v`（12 条）。**任务**：把 `HSPrefix.tail_safe` 的五项义务从两条具体运行搬到任意执行上，逐项给出 YES、NO 或所缺的具体引理。

## 五项义务，本轮的结果

| 证明义务 | 本轮结果 | 所缺 |
|---|---|---|
| `RResolve.Resolves0` | **从运行推出**（`resolves_of_run`） | `HFMulti.Framings` 与 `SORead.STRun`，两者 `DomBoth` 都不给 |
| `RHccI.HCCI qok (strip o c)` | 未动 | 候选对前缀的整段判断 |
| `RResolve.StatOK` | **运行侧已证**（`idled_is_408`、`statok_from_server`） | 状态表与服务器状态码的对应（F231 的状态表部分） |
| `RResolve.FinalOK` | **运行侧已证**（`last_record_final`、`finalok_of_run`） | 同上，另加状态码范围条件 |
| `RResp5.Agree` | 未动 | 视图忠实性（F214–F217） |

## Resolves0：从运行推出，代价是 Framings

`resolves_of_run` 的形状是这样的：服务器读了 `i` 条请求，客户端发得更多，客户端在序号 `i` 上归档的那条记录——连接自己的那条响应——是归档里的最后一条，也是那里唯一的一条。结论是：存在服务器自己那 `i` 组的表 `gtab`，使得**任何**以该表加上一条标签为 `None` 的连接级条目为 `ig`、并按常规方式投影这条运行的观察，都满足 `Resolves0`。

证明要用的两条，本轮不藏着：

- **`HFMulti.Framings`**。从运行走到例外所要的「客户端归档与服务器分组在前缀上相符」，现有的路（`HSProjSeq.gs_build`、`HFMulti.received_recorded`）都经过它。`dom_both_framings_no` 明确登记 `HSBoth.DomBoth` 不给它：F223 的反例就在这个域里。所以这一项是**被归约**，不是被消解，而归约到的东西正是响应归属。
- **`SORead.STRun`**，也就是带运行自身标签的 `HFMulti.Steady`。这条前提的来源**尚未判定**：`HSFixed` 对一般 `JRun` 的反例说明 `JRun ⇒ Steady` 是 NO，但那不能直接搬到更强的合规域上，`DomBoth ⇒ Steady` 与目标 408 子域上的前缀 `Steady` 都要单独判定（HS-F234），列在 HS561–HS565。

中间两条是可以单独用的：`prefix_tables` 把 `HSProjSeq.tables_of_run` 里「所有记录都在前 `n` 条请求名下」那条前提去掉——连接级响应破坏的正是它，而 `j < n` 的部分根本不需要它；`prefix_nonempty` 说客户端已经完成的请求在归档里一定有记录。

## StatOK：HF 自己的规则就够

`HFServerConn.Replied` 对 `Idled` 条目没有留余地——恰好一条响应，状态码 408。`idled_is_408` 把它从联合运行里取出来（经 `HFConn.conn_ends` 取服务器一侧、`HFMulti.written_out` 取那一组）。所以**连接级响应的状态与客户端无关**，`statok_from_server` 只要求「状态表为那条区间记的是那一组自己某条响应的状态码」。

## FinalOK：运行给出非中间，但非中间不等于终局

`last_record_final` 是本轮的另一条一般定理：一组的**最后一条记录承载这一组的终局响应**，而且那条响应不是中间响应（由 `SOResp.last_read_final`，取 `n = length - 1`，`lastr_nth` 把 `RResolve.lastr` 换成下标形式）。

但 `Response.interim` 为假并不等于状态码 ≥ 200：它对低于 100 的状态码为假，对 101 也为假。`final_status` 把这段算术写清楚：`100 ≤ st`、`st ≠ 101`、`interim st = false` 三者才给出 `200 ≤ st`。

**这不是算术假象**。`final_status_needs_range` 给出见证：标准把 `Response.status_code` 写成 3DIGIT，所以 42 在语法上就是一个状态码（`RSer.st_bytes_ok`），而它既不是中间响应，也不满足 `FinalOK` 要的 `200 ≤ st`。**HCC v1 的例外在这里预设了语法不保证的东西**。于是 `finalok_of_run` 把两项条件显式写在前提里：状态表为最后一条记录记的是那条响应自己的状态码，以及那条响应的状态码确实是一个状态码且不是 101。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`idled_is_408`（连接级那一组恰是一条 408，纯 HF 规则）、`last_record_final`（一组的最后一条记录承载非中间的终局响应）、`prefix_tables` 与 `prefix_nonempty`（前缀上两侧表相符、已完成请求必有记录），以及 `resolves_of_run`（任意满足该形状的运行投影都满足 408 例外的条件）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「`Resolves0` 只在两条手写运行上验证过」这一项：现在它对任意该形状的执行成立，代价是 `Framings` 与 `Steady` 两条前提：`DomBoth ⇒ Framings` 是 NO（`dom_both_framings_no`），而 `DomBoth ⇒ Steady` 尚未判定。`StatOK` 与 `FinalOK` 的**运行侧**也消除了，剩下的是状态表与服务器状态码的对应。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变已登记的判定。新增一条应当记下的事实：`FinalOK` 不是标准语法给得出的——3DIGIT 允许既非中间也非终局的状态码（`final_status_needs_range`）。这不是对执行域的收窄，而是对 HCC v1 的一项预设的登记。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`Framings`，或者不依赖它的响应归属**。`DomBoth` 推不出 `Framings`（`dom_both_framings_no`）。REF-X 的 `RefRefusals.brief_responses` 给出了一条不依赖 `Framings` 的归属路线，但它的前提含 `NoIdled`，正好排除连接级 408；可能用得上的是前缀里那些正常响应。
2. **`Steady`**：来源尚未判定（HS-F234）。一般执行域上的反例不能搬到合规域上，所以 `DomBoth ⇒ Steady` 与目标 408 子域上的前缀 `Steady` 各要一次判定。
3. **状态表的构造**（F231 的状态表部分）与**区间布局**（F231 的余下部分）。
4. `RHccI.HCCI qok (strip o c)` 与 `RResp5.Agree` 两项尚未动，后者是 F214–F217 的视图忠实性。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1871 -->
