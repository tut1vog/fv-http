# HS-VI-C HS651：消息生命周期与合法中止，以及 F303、F304 的整改

按复审的裁决，HS651–HS654 先交付**独立于候选版本**的协议事实，不去证明 HTTP/2 满足完整的 Core2。本轮交付的是其中两项：**消息边界给出的流生命周期**，和**合法中止与消息生命周期的关系**。新建 `theories/HSH2Core.v`，另在 `theories/HSH2Bound.v` 末尾补上 F303 要求的否定证明。

不新增公理，不修改 HF、HF-X、HCC-X、SD-2.0 或其他研究线的任何文件。

## 一、流的生命周期在执行里，但不在帧里

HTTP/2 自己的流状态机不区分「一条消息」：一条流停在 `Open` 上，可以连着发出好几个字段段。所以生命周期必须从**消息**上读，而 HTTP/2 切出消息靠的是状态码类别（`HFXH2Msg.parts`、`HFXH2Msg.interim_unit`），不是帧的边界。

- `HSH2Core.said_subs`：一端在一条流上的承诺序列，直接从它自己的消息切分读出——每条消息一个开始（带它的终局标志），消息完整的地方一个结束。
- `HSH2Core.said_living`：**这个序列是活的**，而且是按 SD-2.0 自己的定义（`TRDown.Living`，加在只装这些承诺的 tale 上）。`HSH2Core.sub_phase_tale` 说这里算的相位就是 `TRDown.phase_of`，不是另起炉灶。
- `HSH2Core.phase_ends`：流上最后一条消息带 END_STREAM 时，SD-2.0 算出来的相位正是 `Finished`。

所以「任意多条中间响应、至多一条最终响应、结束之后没有别的」这件事，HTTP/2 的执行语义**确实保留了**——代价是它来自状态码类别而不是帧，这一点和 HS644 的 `EndsStream`／`FinalResp` 之分是同一件事。

## 二、三处不吻合，每处都有见证

- `HSH2Core.subs_shape`、`HSH2Core.no_tunnel`：消息切分只给出开始与结束，**没有别的**——没有放弃，也没有隧道。重置在执行里，但在消息之外（`HSH2Proj.own_rst`）；隧道（CONNECT）在这一层模型里没有。
- **最要紧的一条** `HSH2Core.early_breaks_living`：HF-X 的 `HFXH2Ex.early` 是一条合法的 HTTP/2 执行——服务器把最终响应**整条发完**，然后在同一条流上发 RST_STREAM（NO_ERROR）。这正是 [RFC 9113 §8.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1) 自己写的情形：服务器不需要请求体的剩余部分，于是请客户端别再发了。把这个重置放到承诺序列旁边，根本没有一个承诺能记它：`HSH2Core.nothing_after_final` 说 `TRDown.moves` 从 `Finished` 出发**对任何承诺都是 `None`**，`HSH2Core.nothing_after_final_here` 把这一点放回相位计算里。而 `HSH2Core.early_breaks_living` 算出那条执行上服务器的承诺序列正好停在 `Finished`，同一条流上 `own_rst Server (told early) 1 = true`。

  `HSH2Core.reset_after_done_allowed` 说明协议自己的状态机允许那一步（`advance Server HalfLocal Local Reset = Some Closed`，而从 `Closed` 出发才是 `None`），`HSH2Core.early_is_a_run` 给出这条执行确实可达（引 `HFXH2Ex.answered_early`）。

这是给 SD-2.0 的一项**发现**，不是修补：本轮没有改 `TRDown` 的任何东西。它说的是，如果核心要适用于 HTTP/2 的执行，`Living` 必须允许从 `Finished` 进入 `Stopped`，或者重置不能当作 `Abort`。

## 三、事务来源这一半，HS649 已经给了答案

`TRDown.Made` 问的是「这条消息是用哪条上游连接的第几次读做出来的」，而 `HSH2Bound.origin_not_from_conns` 说没有任何连接事件上的谓词能判定这件事。所以这是端点自己记录里的事实，HF-X 正是把它记在那里（`HFXH2Front.h2_origin`）。这一条不需要再做工作。

## 四、F303：补齐完整性的否定证明

`XOneDec.completeb_ok` 只提供「布尔为真 ⇒ `Complete`」，所以 `HSH2Bound.gives_up_open` 的 `completeb1 = false` 还不是 `¬Complete`。本轮直接补上命题本身：

- `HSH2Bound.not_finished_going`：观察里只要有一条流，客户端写过、服务器读过，而服务器自己的响应记录还是 `Going`，就不满足 `XOne.Finished`（`Finished` 的第三条要求服务器读过的流在它自己两个记录上都已了结，另一支要求服务器没读过）。
- `HSH2Bound.gives_up_not_complete`：于是 `gives_up` 上**两种观察都 `¬Complete`**，这回不依赖布尔判据。

这里没有用 `XOne.prefix_not_safe`：它要求 `PrefixOK`（含 `Evidence`），本轮不需要那个前提就能得到否定结论。

还要如实说明两件事：`HSH2Bound.no_reset_same_obs` 是**充分条件**（没有相关重置时两种观察相等），反方向没有证；本轮也**没有**证出两种投影给出不同最终安全判定的执行，已经证明的是观察状态有差异、以及两者在 `gives_up` 上都不完整。

## 五、F304：重置条件的准确表述

`HSH2Cond.f_both_reset` 实际要求的是

$$SentReset_S(i) = SentReset_C(i)$$

即**双方发送重置的事实一致**：两端都发过算一致，**两端都没发也算一致**，只有单边发了才不满足。报告里原先概括成「两端都发过重置」的地方已经改正；它与「双方如何认定流已终止」之间，本轮不宣称一般性的严格蕴含。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| 消息切分给出的流生命周期 | **YES（一般）** | `HSH2Core.said_living`、`HSH2Core.phase_ends` |
| 合法中止落在消息生命周期里 | **NO** | `HSH2Core.early_breaks_living`（`TRDown.Living` 对它没有相位） |
| `∀e∈D, Safe(π(e))` | **OPEN** | `Evidence`、`Finished` 的其余分量 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | `gives_up` 上已有 `¬Complete`（`HSH2Bound.gives_up_not_complete`），但 `¬Conflict` 还没证 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧不动，第一组已冻结。

## 本轮的定理

`theories/HSH2Core.v`（新建）：`sub_next`、`sub_phase_at`、`sub_phase`、`sub_phase_app`、`sub_phase_tale`、`step_open`、`step_close`、`ready_msg`、`ready_open`、`closed_b`、`subs_of`、`said_subs`、`subs_to`、`living_parts`、`other_stream`、`said_living`、`phase_ends`、`subs_shape`、`no_tunnel`、`nothing_after_final`、`nothing_after_final_here`、`reset_after_done_allowed`、`early_is_a_run`、`early_breaks_living`。

`theories/HSH2Bound.v`（追加）：`not_finished_going`、`gives_up_not_complete`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2549 -->
