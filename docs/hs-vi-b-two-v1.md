# HS-VI-B HS632：双请求流水线的真实执行接入统一观察

HS630 把一条真实 HF 执行的记录投影成 `XOneH1B.hobs` 并证明它满足 `HSXNormal.NormalObs`，但那条执行只有一次交换。一次交换分不出走私关心的那些顺序：只有一条请求和一条响应时，响应没有别的请求可以被错配到。本轮取最小的能分出顺序的执行——客户端在收到任何响应之前先后发出两条 GET，服务器读出两条、各答一条、客户端各自归档——走同一条投影。

Rocq 文件是新增的 `theories/HSXPipe.v`（26 条结果）。HS 一百三十一个文件<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXLife HSXNormal HSXObs HSXPipe HSXViews = 2294 -->共有 2294 条定理、引理与推论。本轮没有引入公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。没有修改 HF、HCC-X 或其他研究线的任何文件。

## 一、运行

HF 自己已有这条执行：`HFMultiEx.two_done` 给出 `Steady cl2 origin2 (two_k, two_s)`。本轮把同样的步骤重走一遍，改用 `SORead.ST_step`，为的是拿到客户端自己的读取标签——第一条响应在 `0 .. length ok3` 读出并归档到请求 0，第二条在 `length ok3 .. 2 * length ok3` 读出并归档到请求 1。

```coq
Definition l_two : list jev :=
  jn 12 ++ [JRec 0 0 (length ok3); JRec 1 (length ok3) (length ok3 + length ok3)].

Theorem two_run : STRun cl2 origin2 l_two (two_k, two_s).
```

十四步里前十二步不产生读取记录，末两步是客户端的两次归档。标签不是手写进去的：`SORead.jlab` 从两端状态算出每一步的标签，`l_two` 只是把算出来的结果写下来，类型检查负责核对。

## 二、观察：两端各自算

`two_xf` 的来源表与 HS630 的 `first_xf` 相同（请求写出取 `c_out`、请求读取取服务器日志、响应写出取 `s_said`、响应读取取 `c_got` 与运行标签），只是每张表都是两行。手工给的仍只有 span 布局要的响应文本列表 `[ok3; ok3]`，`two_out` 证明它拼起来就是服务器写出的字节。

两端的表相同，仍是证出来的：

```coq
Lemma two_dirq_same cx g : two_qrd cx g = cl_writes cx g two_k.
Lemma two_dirr_same : cl_takes_full two_k l_two = srv_writes_full two_s [ok3; ok3].
```

**在两条交换上，`two_dirr_same` 才真正有内容**：它说客户端归档在请求 1 名下的那段区间，正是服务器为自己第二次交换写出的那一段。响应方向的一条行由（区间，归属键，视图）三项组成，三项逐行相等，所以

- 第二条响应没有被归档到请求 0（否则键不等），
- 归档到请求 1 的区间不是第一条响应的区间（否则区间不等），
- 两端对同一条响应的视图相同（`two_cmeth` 说两端取的方法相同）。

这正是一条走私见证必须破坏的东西。本轮证的是「在这条执行上没有被破坏」，不是「任何执行都不会被破坏」。

## 三、裁决

| 结果 | 内容 |
|---|---|
| `two_xf_wf` | `XOneH1B.HWF`（两方向的区间序列用 `HSAfter.seq_two`） |
| `two_xf_normal` | `HSXNormal.NormalObs`，前提只剩 `HSOne.TargetDet` |
| `two_xf_safe` | `XOneH1B.HSafe` |
| `two_xf_not_viol` | `~ XOneH1B.HViol` |
| `two_xf_not_gap` | `~ XOneH1B.HGap` |

与 HS630 相比，`NormalObs` 里有两项在本轮不再是空条件：

- `Konce`（同一个键最多一行响应写出）：两行两键，要逐对检查；
- 四张生命周期表各有两项，`AllEnded` 与 `Covers` 要对两个键都成立。

## 四、请求区间与缓冲区

与 HS631 对 HS-F265、HS-F266 的做法相同，这里也补齐：

| 结果 | 内容 |
|---|---|
| `two_jrun` | 这条运行给出 `HFConn.JRun` |
| `two_srv_reads` | `HSXObs.SrvReadRows`：两行请求都是服务器读取的记录 |
| `two_read_spans` | 两行的区间分别是服务器第一次、第二次读取的 `HSJoint.ReadSpan` |
| `two_buffers` | 两端都没有未读未写的字节，客户端等待队列为空，归档条数等于发出条数 |

完整性标志仍是观察声明的字段，统一提取留给 HS637。坐标按 SD-II 的 V-15 是原始通信字节。

## 五、这条结果的位置，以及还差什么

按 HS-F261 的三层归档，本轮仍在第三层，实例从一条变成两条，而且第二条是流水线：

| 命题 | 状态 |
|---|---|
| 满足 `NormalObs` 的良构观察判 Safe | 已证（HS626） |
| 某一条真实 HF 执行产生这样的观察 | 已证（HS630 单请求、本轮双请求流水线） |
| 正常 HF 执行**必然**产生这样的观察 | 仍 OPEN |

还差的仍是一般投影定理。本轮这条执行上的相等是算出来的，不是从引理导出的；一般形式要走 `HFConn.conn_ends` 给出的前缀前提与 `HSJoint.conn_read_at`，并且不能把「两端记录相等」写进执行域。HS634 起做这一步。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（HEAD 定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`（单请求）与本轮的 `HSXPipe.two_xf_safe`（双请求流水线），两条都是投影出来的真实执行 |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据（`HSXLife.part_q_gap`、`part_r_gap`、`switch_take_gap`），还没有落在判据上的具体执行 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。

## 本轮的定理

`theories/HSXPipe.v`（新建）：`two_run`、`two_out`、`two_said`、`two_cmeth`、`two_dirq_same`、`two_dirr_same`、`two_hq_bw`、`two_hr_bw`、`two_tabs`、`two_keys`、`two_keys_r`、`two_dirq_normal`、`two_dirr_normal`、`two_sp_q`、`two_sp_qr`、`two_sp_r`、`two_sp_rr`、`two_xf_wf`、`two_xf_normal`、`two_xf_safe`、`two_xf_not_viol`、`two_xf_not_gap`、`two_jrun`、`two_srv_reads`、`two_read_spans`、`two_buffers`。
