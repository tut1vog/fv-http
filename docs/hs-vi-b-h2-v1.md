# HS-VI-B 第二组 HS639：冻结纯 HTTP/2 目标域

HS-VI-B 第一组（HTTP/1.1）已经以条件性的响应对应总定理收敛。本轮开始第二组「HTTP/2 单连接事务一致性」的第一项：审查 HF-X-IV、HF-X-V 的执行定义，冻结纯 HTTP/2 的目标域。范围限于**单连接纯 HTTP/2**，不含 HTTP/2 到 HTTP/1.1 的转换。

本轮同时办三件文档上的事：第一组的冻结登记（含重启条件）、HS-F283 的登记，以及 HS-F284、HS-F285 对第一组报告措辞的整改。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 零、HS-VI-B 第一组的冻结登记

| 研究命题 | 结论 | 依据 |
|---|---|---|
| 限定正常执行域上请求与响应记录能否建立严格对应 | **YES** | `HSXConv.normal_match` |
| 是否已经消除归档顺序的直接假设 | **YES，有条件** | `HSXConv.got_keys_filed`、`HSXConv.recs_indexed_filed`，条件是 `HSXConv.FiledRun` |
| 是否已经建立完整响应的 `rsp_sim` | **YES** | `HSGot.steady_said_sim` 经 `HSXIdx.recs_full` 合成 |
| 是否已经证明正常执行域全部满足 HCC-X | **OPEN** | 字段视图缺口见 HS-F280／HS-F283 |
| 是否已经证明全部合规 H1 执行不存在事务失步 | **OPEN** | — |
| 是否已经发现 HTTP 标准允许真实请求走私 | **尚未证明** | — |

不再主动扩展的四项：H1 的字段语义、完整性标志、关闭定界、异常响应分支。

**重启条件**（满足其一即可恢复第一组的扩展）：

1. SD-II 或 SD-TR 修改了字段比较或事务关系的定义，使 `HSXConv.normal_match` 的结论需要重新陈述；
2. `Response`／`RSer` 层给出规范序列化字节上的解析确定性结果（HS-F280／HS-F283 的那条），使字段视图一致可以在不加归一化前提的情况下成立；
3. 其他研究线需要 H1 的完整性标志或关闭定界的执行依据；
4. 出现合规 H1 执行的事务失步见证。

## 一、HF-X-IV、HF-X-V 的执行定义

HF-X 已经全线冻结（[`hf-x-viii-v1.md`](hf-x-viii-v1.md) 第十节），HS 只能从它第六节的稳定引用接口取用结论。HTTP/2 这边有三层执行定义，强度依次递增：

| 层 | 定义 | 事件与状态 | 它要求什么 |
|---|---|---|---|
| 独立端点（HF-X-V） | `HFXH2Free.IRun`、`HFXH2Free.iev`、`HFXH2Free.ist` | 说、写、到达、读、拒绝、停、结束、离开；状态记每端造出的字节、写出与到达的数量、已读对端字节数与三个开关 | 只记录发生了什么，不要求任一端理解对端 |
| 帧解释合规（HF-X-V） | `HFXConform.H2Conforms` 与 `HFXConform.h2_both` | 同上 | 两端各自按 HF 的机器造帧、读帧，于是对已读的共同前缀帧边界与字段含义一致——只到**帧**一级 |
| 线路执行（HF-X-IV） | `HFXH2Wire.WRun`、`HFXH2Wire.wev`、`HFXH2Wire.wst` | 事件带上帧片、表容量与解出的流内条目；状态里有流簿 `w_u`、每端生成的帧、写出／到达／已读计数与两个方向的解码器 | 读方对帧的理解就是写出时的意思（`WRun` 自己没有拒绝事件） |

把前两层接到第三层的，是 `HFXH2Into.Behaves`：它比 `H2Conforms` 强，除帧的解释外还要求每端维护自己的流状态簿；`HFXH2Into.into_run` 证明两端都 `Behaves` 时，发生的事就是一条 `WRun` 执行，逐事件相同（拒绝事件除外），另需 `forall e, limit e <= big`。

## 二、冻结的纯 HTTP/2 目标域

`theories/HSH2Origin.v` 的 `H2Normal`：

- `HFXH2Free.IRun t s`：一条纯 HTTP/2 连接的执行；
- `forall e, HFXH2Into.Behaves (pol e) (limit e) e t (L e)`：两端各自按 HF 的机器处理给它的字节，谁也没有被告知对端的意思。

两项都只说一端，不预设两端理解相同，也不预设任何交付。域里**不含**：HTTP/2 到 HTTP/1.1 的转换、代理与跨连接归属、服务器推送与优先级（按 HF-X 的可信边界，HTTP/3 的推送与优先级同样不在内）、以及任何安全判定。`limit e <= big` 是取用 `into_run` 必须带的表容量条件，写在域上。

## 三、可用接口清单

| 接口 | 它说的是什么 | 需要的条件 | HS 能不能直接用 |
|---|---|---|---|
| `HFXConform.H2Conforms`、`HFXConform.h2_both` | 两端对帧的解释一致 | 两端各自 `H2Conforms` | 能，但只到帧一级，推不出任何关于消息的结论 |
| `HFXH2Into.Behaves`、`HFXH2Into.into_run` | 两端各自按 HF 的机器行事时，发生的事就是 `HFXH2Wire.WRun` 的一条执行 | 两端 `Behaves`（强于 `H2Conforms`），加 `limit e <= big` | 能，这是从独立合规走到消息层的唯一通道 |
| `HFXH2Msg.kept_said` | 一端在一条流上保留的内容，是对端在这条流上所说内容的开头 | `WRun` | 能，先经 `into_run` |
| `HFXH2Msg.delivered_said` | 在一条流上完整读到的消息，就是对端在这条流、这个方向上生成的同号消息 | `WRun` 加 `HFXH2Msg.Delivered` | 能，同上；`Delivered` 是读方一端可查的条件 |
| `HFXH2PairEx.stream_wrong` | 即使每条连接的通信内容完全相同，代理的响应归属仍可能不同 | —（见证） | 反面结论：流标识不保证跨代理归属 |
| `HFXH2FreeEx.skipped` | 丢弃头块却不解码，可能破坏后续解释一致性 | —（见证） | 说明压缩状态维护义务为何必要 |
| `HFXConform.agree_without_delivery` | 解释一致推不出「此刻已交付」 | —（有限前缀见证） | 决定了完整交付必须写成前提 |

三条不能越级取用的界线：帧解释一致推不出消息层结论；解释一致推不出已交付；归属不是解释一致的推论。

## 四、本轮的两条定理，以及它们落在 P1–P4 的哪里

- `HSH2Origin.h2_stream_origin`：在 `H2Normal` 上，存在逐事件对应的 `WRun` 执行，并且其上一端在某条流上完整交付的消息（`HFXH2Msg.Delivered`）就是对端在同一条流、同一方向上生成的同号消息（`HFXH2Msg.Generated`）。
- `HSH2Origin.h2_stream_front`：同一执行上，一端在一条流上保留的内容是对端在这条流上所说内容的开头。

对照本组的四个命题：

| 命题 | 本轮状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 单连接上成立：交付与生成同流同号（`h2_stream_origin`），但以 `Delivered` 为前提 |
| P₂ 两端对该消息的解释一致 | 帧一级由 `h2_both` 给出，消息一级由 `WRun` 的读取语义给出；本轮没有把它独立陈述为 HS 的定理 |
| P₃ 响应确实为对应请求生成 | **未证**。本轮的对应是同流同号的消息来源，不是事务因果 |
| P₄ 全部局部对应能够组成一致的事务历史 | **未证，且不预先假定可由 P₁∧P₂∧P₃ 推出**；与 SD-TR-V-B 的联合事务精化对接，不重复建设 |

## 五、HS-F283、HS-F284、HS-F285 的整改

### HS-F283（登记，不继续解决）

第一组报告原先写「缺口不在协议，而在证明接口」，这个结论过强，已改为登记：

> 已确认现有证明接口存在信息损失。该损失是否仅源于证明接口，或者反映形式化解析语义允许的实际差异，仍为 OPEN。目前没有获得合规执行反例。

理由有两条，都来自评审：`RSer.rser_roundtrip` 给的是**一条**精确解析结果的存在性，推不出所有合法解析结果的精确一致；而且还需要判断正常 HF 执行里的全部相关响应是否都落在 `RSer.rser_ok` 与 `RSer.rser` 覆盖的范围内。`HSXConv.Squeezed` 归类为**已证充分条件**：没有被证明是必要条件，也没有被证明是 HTTP 标准自身的义务。按裁决，不修改 HF 合规域，不放宽 HCC-X，HS 不继续解决该问题。

### HS-F284（完整执行域）

第一组报告的「仍未消除的前提只剩两项」已改写：先完整列出基础执行域 `FiledRun(c, d, l, (k, s)) ∧ Framings(k, s) ∧ reads(k)`（其中 `FiledRun` 继承 `STRun` 的逐步数量限制 `s_done ≤ length (c_sent)`，并要求每个前缀状态满足 `FiledAt`），再把 `pre_final (s_pre s) = false` 与 `rlen (recs l) = cpos k` 称为**在既定基础执行域之外仍需的两项条件**。

### HS-F285（同序号对应，不是生成归属）

`HSXConv.normal_match` 给的是 `c_sent` 第 `i` 项、`s_said` 第 `i` 项与 `HFDuplex.Wrote` 之间的对应，定理陈述并没有要求 `nth_error (s_log s) i = Some (Took q')`，`HFMulti.Framings` 本身也仍然允许 `Refused`、`Idled` 之类的日志条目。所以第一组报告改用**同序号响应组及读取语义对应**这一表述，更强的事务生成归属交给 SD-TR 的统一事务关系。

## 六、本轮没有做的

- 没有给出 `H2Normal` 的非空见证运行（HS641 的任务）。
- 没有把 `HFXH2Msg.Delivered` 从执行规则推出；按界线 2，这是应该的。
- 没有区分请求方向与响应方向，也没有涉及 `RST_STREAM`、`GOAWAY` 与合法提前结束（HS646）。
- 没有把这个域接到任何安全判定或观察上（HS641 起）。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈D, Safe(π(e))` | **OPEN** | 本轮没有把这个域接到任何安全判定上 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Gap(π(e))` | **OPEN** | 同上；HTTP/2 的投影与判据尚未定义 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Origin.v`（新建）：`h2_stream_origin`、`h2_stream_front`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Origin HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2402 -->
