# HS-V-A：连接级响应，以及它让候选付出的代价（HS462）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjIc HSProjIg HSProjNone HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1460 -->

新文件 `theories/HSProjNone.v`，7 条定理 ＋ 1 个定义，无公理、无 `Admitted`。

## 1. 什么是连接级响应

服务器没有读到对应请求就写出的响应，就是连接级响应，`RHccI.ig` 把它标成 `None`。HF 里最直接的一类是 `Idled` 记录——RFC 9110 §15.5.9、RFC 9112 §9.5 的 408。SD-II 已经裁决（R-III-7）：这种响应的因果来源是连接，不是碰巧排在同一序号上的那个请求；客户端完全可能已经发出了它。

## 2. 两个结论，第二个是对 HS459 的更正

- `idle_no_read`：空闲序号上服务器没有读到任何请求，所以投影在那里没有读取事件——`HSProjReq.ir_of` 在第一条非 `Took` 的记录处就停了。
- **更正**：`HSProjIg.IgSpec` 只把标签 `Some i` 绑到 `s_said` 在 `i` 处的那个组上，而空闲组**确实**有这样一个条目，所以单靠 `IgSpec`，408 可以被标成同序号那个请求的回答。这不忠实。`IgTagOk` 补上缺的条件——标签必须指向服务器**真的读到过**的请求（`nth_error (s_log s) i = Some (Took q')`）——`idle_forces_none` 证明它在空闲序号上强制 `None`；`igspec_tagok` 给出 HS459 的列表何时满足它（覆盖的每个组序号在日志里都是 `Took`）。

这个缺口是本线自己发现并登记的，不是等评审指出来的。

## 3. 候选在这里的判定

形状本身就决定了结果：该请求名下没有任何响应实例，而客户端名下有一条记录，于是 `RHccI.LRespI` 的前缀条件不成立（`lrespi_fails`、`idle_record_breaks_lrespi`），`RHccI.HCCI` 随之不成立（`idle_record_not_hcci`，经 `HSHccFix.hcci_parts`）。

**按 SD-II 的裁决，这是候选误判了这次执行（R-III-7），不是协议的缺陷。** 本轮没有为了躲开这个判定而做任何安排：条件照写，判定照报。按用户定下的原则，HS 不靠排除 `HFMultiEx.idle_crosses` 来维持正面结论。

还欠的是：一个客户端**真的**把这条记录归档了的运行。HS-IV 把它登记为 OPEN，现在仍然欠着，属 HS464／HS465。

## 4. 与 SD-II 新入口的关系

SD-II 已经给出 HCC v1 的正式入口 `theories/HCCv1.v`（#762，尚未合入 main，冻结待用户定向验收），其中 R-III-7 已修复（`RResolve.idle_safe`：空闲 408 判 Safe）。HS-V 按用户的任务表固定在 `RHccI`（#755 合入 main 后的接口），所以本轮的判定是**在被固定的那一版候选上**的判定；`HCCv1` 合入 main 后，HS 会把候选换过去，并把本轮的 `¬HCCI` 结论重新核对一遍（这正是 HS465 差异回归要做的事）。

## 5. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 空闲序号上服务器没有读到请求，因而投影在该序号没有读取事件；以及：只要标签必须指向真的读到过的请求，空闲组的响应就只能标 `None`。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了「连接级响应该怎么投影」这一项：答案是标 `None`，并且这不是约定而是由 `IgTagOk` 推出的。同时补上了 HS459 遗漏的标签条件。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 改变了一项，但要连同性质一起读：在被固定的候选 `RHccI` 上，「客户端在某序号下归档了一条记录、而服务器在该序号从未读到请求」的观察判 `¬HCCI`（`idle_record_not_hcci`，YES）。按 SD-II 的裁决这属候选误判（R-III-7），不是协议不安全；而且前提里的「客户端真的归档了」还欠见证。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 整条连接的 `ig`／`ic` 拼装与 `RHccI.LRespI` 的全序号形态（HS463）；(b) 客户端归档 408 的具体运行见证（HS464–465）；(c) 请求侧部分读取时的 `ip`（HS457 剩余）；(d) 候选换到 `HCCv1` 后重新核对（等它合入 main）。

## 6. 整改（HS-V-B，F212）

用户指出本文「只要存在 `Idled` 或 `Refused` 就会判为 `¬HCCI`」的说法过强，SD-II 随后按冻结的 HCC v1 给出了解释。两处都要改：

- **三类要分开登记。** HF 的日志项本来就分三类：`Took q`（有明确请求来源的正常响应）、`Refused st m`（请求级拒绝）、`Idled m`（连接级空闲）。HF 自己也这样分——`asked` 对前两类为 `true`，对 `Idled` 为 `false`（`HSProjFix.refused_is_asked`）。
- **`Refused` 不推出 `¬HCCI`。** 按 SD-II 的答复，请求级拒绝应当投影为 `Some i`（它针对的就是服务器正在处理的那个请求），连接级 `None` 只能是起终止作用的 408（`RHop5.conn_inst_resolves`）。而只要某条响应记在请求 `i` 名下，该请求名下的实例表就非空（`HSProjFix.inst_at_some`）——这正是本文 `idle_record_breaks_lrespi` 需要为空的那个前提。所以翻向另一边的机制只对连接级 `None` 成立。
- **`IgTagOk` 是 HS 自己加的限制，不是候选的要求。** 它要求每个 `Some i` 都指向一条 `Took q`，因而把请求级拒绝一并排除在外。候选没有这条要求；真正会判违反的情形是：服务器把一条非 408 的错误响应记成连接级（`None`），客户端却把它当作自己请求的响应。
- **仍然 OPEN 的是**：`Refused` 在读取侧的三种情形（读完整个请求后才拒绝、读到中途拒绝、一个字节都没读就拒绝）如何投影成 `ir` 与 `ip`，属 HS481–HS482。
