# HS-V-B 第一轮：HS-V-A 评审的整改（HS466–HS467）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjNone HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1482 -->

用户对 HS-V-A 的集中评审批准了阶段性收束，并给出六项整改。本轮做前五项——它们要的是**陈述改正**，而不是新的投影工作；最高优先级的 F208 要的是新证明，归 HS468–HS470。新文件 `theories/HSProjFix.v`，6 条定理，无公理、无 `Admitted`。

## 1. 每一项整改

**F208（最高优先级，本轮只改陈述）**：`HSProjConn.ic_of` 只接受 `ig` 作为输入，客户端那一侧的区间是从服务器那一侧算出来的，所以 `recs_at (ic o) i = inst_at (ig o) i` 由构造保证，不是证据。这比评审的说法还要严重一点：不是「两张表用了同一批区间」这种弱证明，而是读取这一侧根本没有进入过输入。`hs-v-a-conn-v1.md` 与 `hs-v-a-ic-v1.md` 已按此改正，并写明整改路线（`SORead.cpos`、`SORead.jlab`、`SORead.STRun`、`SORead.recs`、`SOResp.InstAttribRV`）。在 F208 做完之前，本线不声称两个组件的观察各自独立。

**F209（写出区间含未写出的字节）**：事实成立，并已证明——已登记请求的区间一直铺到客户端决定好的字节末尾（`spans_reach_unsent`），所以 `c_left k <> []` 时最后一段越过了 `length (c_out k)`（`qspan_past_out`）。SD-II 按冻结的 HCC v1 答复：写方记录可以包含已决定但未完全输出的消息，`iw` 不受输出量约束；代价是一项投影义务，`ir` 与 `ip` 的每个区间都必须落在 `c_out` 之内，由 HS 证明。按用户的意见，正面结论先放在 `c_left k = []` 的运行上。

**F210（读取投影的完整性）**：`took_prefix` 在第一条非 `Took` 的记录处就停，所以 `Idled` 或 `Refused` 之后的完整读取不会进入 `ir_of`（`late_took_dropped`）。HS465 收束表里「请求两侧投影忠实 YES」这一行已拆成三行，按用户给的判定：进入投影的每条完整读取都有对应 HF 读取 YES；`NoLateTook` 下全部进入 YES；任意 `JRun` 下全部进入 OPEN。`NoPartial s` 只说终态不在 `Bodying`，能否覆盖读取中断后进入 `Halted` 等状态的历史，以及 `ip = None` 的实际证据，一并登记为 OPEN。

**F211（见证要绑完整观察）**：承认。`one_safe`、`two_safe` 的对外陈述只保留了 `iw` 与 `ir`，没有把 `ig`、`ic`、`ip` 绑到那次执行上。收束表已记为 NO，形如 `exists e o, HFExecution e /\ Projects e o /\ HCCv1.Safe o` 的交付放在 HS476–HS480，其中对应关系不含 `Safe`、`Consistent` 等待证明的结论。

**F212（`Refused` 不等同于 `Idled`）**：报告的说法过强，已改。三类分开登记：`Took q` 有明确请求来源、`Refused st m` 是请求级拒绝、`Idled m` 是连接级空闲，HF 自己就这样分（`refused_is_asked`）。按 SD-II 的答复，请求级拒绝投影为 `Some i`，而只要某条响应记在请求 `i` 名下，该请求名下的实例表就非空（`inst_at_some`）——这正是 `idle_record_breaks_lrespi` 需要为空的前提，所以翻向另一边的机制只对连接级 `None` 成立。`IgTagOk` 要求每个 `Some i` 指向 `Took q`，是 HS 自己加的限制，不是候选的要求。

**F213（HS463 的条件清单）**：条件表漏了主定理实际要求的五个前提（`JRun`、`HeadKnown`、`Steady`、`reads`、第 `n` 组上的 `RespSpan`），又把 `s_pre s = []` 误列为前提。两处都已改正，并把 `s_pre` 那条补成定理：尚未进入 `s_said` 的提前响应自成一组，就在 `vgroups` 的第 `s_done s` 项上（`pre_group_beyond`），所以它是**完整性读法**的条件——`s_pre s <> []` 时 `ig` 漏掉一条已经写出的响应。

## 2. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 三件关于投影与 HF 状态关系的事实：已登记请求的区间铺到决定好的字节末尾而非输出末尾（`spans_reach_unsent`、`qspan_past_out`）；提前响应自成一组且在 `vgroups` 的第 `s_done s` 项（`pre_group_beyond`）；记在请求 `i` 名下的响应使该请求的实例表非空（`inst_at_some`），HF 自己区分请求级与连接级来源（`refused_is_asked`）。
2. **消除了 HCC 的哪一项具体证明义务？** 一项也没有。本轮是把先前声称已消除的义务重新摆正：客户端区间的独立性（F208）退回未证，请求读取的完整性（F210）退回条件成立。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 改变了三项，都是往回收：「请求两侧投影忠实」由 YES 拆为 YES／YES／OPEN；「具体见证绑定完整观察」由隐含成立改为 NO；「`Refused` 组的投影」由 OPEN 改为已定（记 `Some i`）。「客户端区间由实际读取得到」新登记为 NO。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** F208 的独立读取投影（HS468–HS470）；事件投影与服务器区间的对应（HS471–HS472）；单连接执行进入 HCC v1 观察类型的装配（HS473）；请求与响应语义视图接入 `RField5.qview`、`RResp5.rview`（HS474–HS475）；冻结版本上的五条回归（HS476–HS480）；任意有限长度正常连接的通用 `WF`／`Complete`／`Consistent`（HS487–HS490）。

## 3. 这一轮的结果（`theories/HSProjFix.v`，6 条）

`inst_at_some`、`refused_is_asked`、`late_took_dropped`、`pre_group_beyond`、`spans_reach_unsent`、`qspan_past_out`。
