# HS-VI-B HS629：连接级 408 可以先于任何请求，`GenAfterBegun` 不可由域导出

本文是 HS-VI-B 第一组的第一份报告，回答用户交办的判定任务：在同一条具体执行上，`HSFinal.DomRange c d (k,s) (HXRead.spath t)` 与 `HFXRun.XRun c d t (k,s)` 合在一起，能否推出 `HXRead.GenAfterBegun t i`。

**答案是不能，而且反例是域内的合法执行。** Rocq 文件是新增的 `theories/HSXBegun.v`（8 条结果）。HS 一百三十二个文件<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXHead HSXLife HSXNormal HSXObs HSXViews = 2246 -->共有 2246 条定理、引理与推论。本轮没有引入公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。没有修改 HF、HCC-X 或其他研究线的任何文件。

## 一、反例

`HSXBegun.tbegun` 是两步执行：

```coq
Definition tbegun : list xev :=
  [XsTake 0 (Idled []) 0 0 Halted true; XsAnswer 0 [g408] true].
```

服务器在一个请求字节都没有收到的连接上登记一条 `Idled` 条目（空输入时 `HFDuplex.AnswersFor` 的方法标记就是空串，`HSXBegun.answers_nil`），然后写出 `HFMultiEx.r408`，也就是带 `connection: close` 的 408，并关闭连接。RFC 9110 §15.5.9 明确允许这样做。

| 结果 | 内容 |
|---|---|
| `HSXBegun.begun_run` | 这两步是 `HFXRun.XRun cl2 origin_idle tbegun b` 的一条真实执行 |
| `HSXBegun.u408` | 408 的字节与响应对象确实对应（`RspOctets rstrict [] t408 r408 CClose`） |
| `HSXBegun.begun_refusals` | 这条执行满足 `HXRead.RefusalsT`：它根本没有 `Refused` 条目 |
| `HSXBegun.begun_status` | 它写出的唯一响应的状态码是 408，落在 100..599 |
| `HSXBegun.begun_dom` | 于是 `HXTail.own_dom_range` 给出 `HSFinal.DomRange cl2 origin_idle b (HXRead.spath tbegun)` |
| `HSXBegun.not_genafter` | `~ HXRead.GenAfterBegun tbegun 0` |
| `HSXBegun.dom_run_not_genafter` | 汇总：存在域内执行使前件成立而 `GenAfterBegun` 不成立 |

`GenAfterBegun t i` 要求凡是生成了第 `i` 组响应的那个事件，其之前的前缀里客户端已经开始了第 `i` 条请求（`i < length (begun t1)`）。这里 408 是服务器日志的第 0 条，所以它的组号是 0，而前缀只有那一步 `XsTake`，`begun t1 = []`，于是条件要的是 `0 < 0`。

## 二、域里为什么没有能排除它的条件

`HSFinal.DomRange` 是 `HSBoth.DomBoth` 加上状态码范围；`DomBoth` 是 `HSHccFix.ExecRfc` 加两侧的 SHOULD 遵守。`ExecRfc` 是 `HFLimits.LimitsOk` 加一条 HF 自己的联合步路径，其中拒绝条目受 `HFLimits.RefusalEntry` 约束——而这一条只约束 `Refused st f` 形状的条目，对 `Idled` 恒为 `True`。本例的服务器声明 `no_limits`，两侧的层级都是 `Should`，状态码是 408。

真正会排除这条执行的是「服务器答复的消息数不超过客户端发出的请求数」这类计数条件。它属于 `SORead.STRun`，**不属于域**。所以从域里拿不到 `GenAfterBegun`。

## 三、这条判定对 HF-X 意味着什么

`HXRead.GenAfterBegun` 不是可以从域导出的派生性质，而是一条**排除了合法执行的额外条件**。

它直接约束的，是**响应生成事件与请求开始事件之间的顺序**：生成一条响应时，它所登记的那条请求必须已经开始。本轮的见证说明这个条件会排除域内的合法执行——`begun_run` 里服务器先写出连接级 408，客户端此时还没有归档任何响应，也没有哪条请求与这条 408 对应。至于「被排除的运行是否恰好就是连接级响应先行的那一类」，本轮没有证明，要这样声称需要另证一条等价性；本文只主张：这个条件排除了合法执行，而且 `begun_run` 是其中一条。因此：

- HF-X 把它作为显式前提携带是正确的，不应当试图从 `DomRange` 证出来；
- 任何以它为前提的定理，其适用范围都不含连接级响应先行的执行，这一点应当在结论里写明，而不是当成一般执行上的结果；
- 如果要覆盖这类执行，需要的不是加强域，而是把三件事分开记录：响应在这条连接上的组序号、生成这条响应时它对应的请求身份（允许不存在）、以及客户端归档这条响应时使用的请求身份。连接级响应在 HF-X 里本来就有独立语义，它不必对应一条开始读取的请求。

这与 RS 线 RS-F02 要求区分 `Refused` 与 `Idled` 的方向一致：本文的 `begun_run` 正是 REF 之外、HF 执行域内 `Idled` 可达的一条见证，可以直接引用。

## 四、执行域三项报告

本轮不在这条执行上计算 HCC-X 裁决，所以三项报告沿用 HS-VI-A 的登记，没有变化。

| 命题 | 判定 |
|---|---|
| `∀e∈DomRange, Safe(π(e))` | OPEN（正常 HF H1 执行是否全部 Safe 仍未证） |
| `∀e∈DomRange, ¬Viol(π(e))` | NO（HS-VI-A 的 HEAD 见证给出域内 `Viol`，HCC-X v0.1 冻结版） |
| `∃e∈DomRange, Gap(π(e))` | YES（HS625 的生命周期判据与 HS-VI-A 报告） |

本轮改变的不是某个执行域上的 YES/NO/OPEN，而是 HF-X 侧一条投影条件的来源判定。

## 五、给 HF-X 的一项问题

`GenAfterBegun` 现在的形状把「第 `i` 组响应」与「第 `i` 条请求」绑定在同一个下标上。连接级响应的组号来自服务器日志的位置，和客户端请求的编号不是同一个计数。建议在 v0.2 的接口里把这两个编号分开，或者给连接级响应一个不指向任何请求的归属值；在那之前，凡是用到 `GenAfterBegun` 的结论都应当标明它排除了本文这一类执行。

## 附、HS-F263 整改

按评审意见，第三节原先写「它排除的恰好是『连接级响应先于它被归档到的那条请求』这一类执行」，这个说法比已证的内容强：`begun_run` 里客户端根本还没有归档这条 408，而 `GenAfterBegun` 直接约束的是响应生成事件与请求开始事件之间的顺序。现已改为只主张「这个条件排除了域内的合法执行，`begun_run` 是其中一条」，并把后续接口建议改为区分响应组序号、生成时对应的请求身份（允许不存在）与客户端归档时使用的请求身份三件事。
