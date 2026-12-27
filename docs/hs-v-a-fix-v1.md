# HS451–HS453：HS-V 的候选版本、执行域与解释策略，就此固定

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1405 -->

机证在 `theories/HSHccFix.v`（11 条，无公理、无 `Admitted`）。
**本文不证明任何安全性质**，它只把 HS-V 后面要反复引用的三件事钉死。

## 1. HS451：候选版本

用 SD-II #755 合入后 main 上的 `RHccI`：按响应实例的单连接候选 `RHccI.HCCI`，
与候选分开的观察良构 `RHccI.ObsWF`，以及四值裁决
`RHccI.ISafe`、`RHccI.IViol`、`RHccI.IGap`、`RHccI.IIll`。
本文把它们在本实例上取名为 `HSafe`、`HViol`、`HGap`、`HIll`，
并把互斥性接过来（`hverdicts_disjoint`）。

HS-V-B 与 HS-V-C 要分别处理的分解是 `RHccI.hcci_local`，本文记作：

```coq
Theorem hcci_parts o w : iw o = Some w -> ObsWF o -> Known o w ->
  (HCCI hok o <-> ILAlign o w /\ ILSem hok o w /\ LRespI o w).
```

`RHop3` 以及更晚的多跳接口**不在**本轮范围内。随这一版本一起登记的 SD-II 裁决有两条：
`HFMultiEx.idle_crosses` 的差异属**候选误判**（R-III-7），不是协议缺陷；
以及「无走私」一律写作 `SDCore.ChainSmuggling`，不写「SD 1.0」。

## 2. HS452：基础执行域，分三层

分层的意义在于每一层能支持的主张不同。

| 层 | 定义 | 它支持的主张 |
| --- | --- | --- |
| `ExecBase c d k s` | `HFConn.JRun c d jfresh (k, s)` | 形式化协议本身的性质 |
| `ExecRfc c d b ss` | `HFLimits.LimitsOk` ＋ 该运行服务器步上的 `HFLimits.RefusalStep` | RFC 义务 |
| `ExecPolicy c d b ss` | `ExecRfc` 再加 `HFLimits.CloseOn408` | **额外部署策略**，已被裁决为此 |

```coq
Theorem exec_policy_rfc c d b ss : ExecPolicy c d b ss -> ExecRfc c d b ss.
Theorem exec_rfc_base c d k s ss : ExecRfc c d (k, s) ss -> ExecBase c d k s.
Theorem dom_keep_policy c d b ss : DomKeep c d b ss -> ExecPolicy c d b ss.
```

HS-IV 的两个冻结域落在策略层里，并且另加了对客户端（`HSClose.NoDriftStep`）
和（`HSFixed.DomShould`）对服务器合规等级的条件；HS-V 在用到它们的地方会写明。
`exec_layers_nonempty` 说明三层都非空（HS319 的见证同时在三层里）。

**要点**：凡是需要 `ExecPolicy` 这一层的结论，都不能说成「HTTP 标准自身的保证」。

## 3. HS453：解释策略

值类型取**完整的 `Spec.request`**（方法、目标、版本、字段及顺序、正文、Trailer 及顺序），
`hok := SpRun.req_sim`，都按 SD-II 的裁决，**只批准用于本执行域**。

```coq
Definition hok : request -> request -> Prop := req_sim.
Lemma hok_refl q : hok q q.
Lemma hok_sym q q' : hok q q' -> hok q' q.
Lemma hok_trans q1 q2 q3 : hok q1 q2 -> hok q2 q3 -> hok q1 q3.
```

**G3 一并登记**：`SpRun.sq` 压缩的是**所有**连续空格，不只是 obs-fold 展开出来的那些
（对照 SD-II-N 的 `SNField.quote_missed`：没有折行的 `filename="a  b"` 与 `"a b"` 也被视为相同）。
所以 `hok` 不是通用的语义等价关系，本文也不作更强的主张。
「无 obs-fold 的正式 HF 执行上，能否从共同原始字节推出字段值完全相等」仍是 OPEN，
登记为局限，不阻塞 HS-V。

## 4. 本轮四问

**一、本轮从 HF 协议执行本身新增证明了什么？**
只有执行域三层之间的包含关系与非空性，没有新的协议性质。这是刻意的：
本文的作用是固定接口，避免后面在不同口径之间来回。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有消除。它把 HS-V-A 余下的投影任务放到了确定的接口上：
`RHccI.iobs` 的五个分量、`ObsWF`、`Known`，以及 `hcci_parts` 的三项分解。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
没有。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
投影本身（HS454–HS460）：请求写出与读取两侧的区间、服务器响应实例的区间与真实来源、
客户端记录；随后是 `ObsWF`、`Known` 与完整性（HS461–HS463）。
请求侧已有可直接复用的材料——`HSJoint.WriteSpan`、`HSJoint.ReadSpan` 与
`HSJoint.conn_span_match`（读写区间相等）、`HFConn.conn_requests`（读到的请求与发出的请求 `req_sim`）。
响应侧的实例区间仍只有 `SOResp.InstAttribRV` 这类部分证据。

## 5. 检查

- `theories/HSHccFix.vo` 编译通过。
- `scripts/check-hs.sh`：`ok: 1405`，64 个文件，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
