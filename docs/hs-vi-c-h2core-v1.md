# HS-VI-C HS651：消息生命周期与合法中止，以及 F303–F306 的整改

按复审的裁决，HS651–HS654 先交付**独立于候选版本**的协议事实，不去证明 HTTP/2 满足完整的 Core2。本轮交付的是其中两项：**消息边界给出的流生命周期**，和**合法中止该怎么读**。新建 `theories/HSH2Core.v`，另在 `theories/HSH2Bound.v` 末尾补上 F303 要求的否定证明。

第二轮复审提出的 F305、F306 已在本 PR 内整改完成，本文是整改后的版本。

不新增公理，不修改 HF、HF-X、HCC-X、SD-2.0 或其他研究线的任何文件：相位机用的是 `TRDown` 自己的 `phase`、`moves`、`phase_of`、`Living`。

## 一、流的生命周期在执行里，但不在帧里

HTTP/2 自己的流状态机不区分「一条消息」：一条流停在 `Open` 上，可以连着发出好几个字段段。所以生命周期必须从**消息**上读，而 HTTP/2 切出消息靠的是状态码类别（`HFXH2Msg.parts`、`HFXH2Msg.interim_unit`）。

- `HSH2Core.said_subs`：一端在一条流上的承诺序列——每条消息一个开始，带这条消息的**种类**，消息完整的地方一个结束。
- `HSH2Core.said_living`：这个序列是活的，而且是按 SD-2.0 自己的定义（`TRDown.Living`）。`HSH2Core.sub_phase_tale` 说这里算的相位就是 `TRDown.phase_of`，不是另起炉灶。
- `HSH2Core.phase_ends`：流上最后一条消息带 END_STREAM 时，相位正是 `Finished`。
- `HSH2Core.subs_shape`、`HSH2Core.no_tunnel`：切分只给出开始与结束，没有放弃，也没有隧道。重置在执行里，但在消息之外（`HSH2Proj.own_rst`）；隧道（CONNECT）在这一层模型里没有。

**范围要说准（F307，尚未完成）**：`said_living` 讲的是**切分算法产生的序列具有什么形状**，它不需要 `WRun`。合法执行中实际开始的响应实例是否确实与这个切分一致——每条实际开始的响应都被记录、两条独立的最终响应不会被并成一条、消息结束之后的事件不会被隐藏——是另一项义务，本轮**没有**证，已登记为 F307，HS653 来做。

## 二、F306：终局性用种类，不用 END_STREAM

原先 `subs_of` 把 `Open` 的布尔参数取自 `EndsStream`，但那个参数的含义是「这是不是最终响应」，两者在未完成的消息上不同（HS644 的 `HSH2Src.final_before_end`）：

| 响应状态 | `FinalResp` | `EndsStream` |
|---|---|---|
| 103 中间响应 | false | false |
| 200 已开始、正文未结束 | **true** | **false** |
| 200 已完整结束 | true | true |

整改后：

- `Open` 的终局性取自**消息种类**（`HSH2Src.FinalResp`，即状态码类别），消息是否完成由 `Close` 单独表达。
- 回归见证 `HSH2Core.final_before_end_subs`：在 `gives_up` 上，服务器流 1 的正在发送的 200 现在记成 `[Open 1 true None]`，相位 `Sending true`；按原先的写法会记成 `Open 1 false`。
- `HSH2Core.subs_front`：**提取保持执行前缀关系**——读到流的更多内容只会追加承诺，先前读出的序列仍是现在读出序列的开头：

  $$e_1 \preceq e_2 \Longrightarrow \mathrm{Subs}(e_1) \preceq \mathrm{Subs}(e_2)$$

  它的前提正是执行会给的事实：结束该流的那个单元之后，这条流上不再说任何东西（`HFXH2Msg.after_fin`）。**若终局性仍取自 END_STREAM，这条性质不成立**：已经读出的 `Open false` 会在最后一段正文到达后变成 `Open true`，等于回头改写已经发生的历史。这正是 F306 指出的问题，前缀安全性对 SD-2.0 尤其要紧。

## 三、F305：合法重置该怎么读

RFC 9113 §8.1 允许服务器在不依赖剩余请求内容时，发完整条响应后再发 `RST_STREAM(NO_ERROR)`，并要求客户端不得因此丢弃已收到的响应。HF-X 的 `HFXH2Ex.early` 就是这样一条执行，协议自己的状态机也允许那一步（`HSH2Core.reset_after_done_allowed`：`advance Server HalfLocal Local Reset = Some Closed`，从 `Closed` 出发才是 `None`），可达性见 `HSH2Core.early_is_a_run`。

本轮**实际证明的**是 `HSH2Core.early_final_then_reset` 的三件事：响应已经结束、服务器确实发了重置、从消息读出的承诺序列停在 `Finished`；再加上 `HSH2Core.nothing_after_final`：从 `Finished` 出发对任何承诺都没有下一步。合起来只能得到一个**条件结论**——*如果*把那个重置记成该事务的放弃，序列就没有相位。

按裁决登记如下：

| 命题 | 判定 |
|---|---|
| 合法最终响应结束后可以发送重置 | **YES** |
| 当前消息投影满足 `Living` | **YES** |
| 把该重置追加为同一事务的放弃后仍满足 `Living` | **NO**（`nothing_after_final`） |
| `Living` 误拒合法 HTTP/2 执行 | **尚未成立** |

那个「如果」正是问题所在，本文不去裁定它。服务器已经答完，它要停的是**请求方向**，响应事务依然完整，所以优先要试的读法是「请求传输方向的中止，同时保留响应事务的完成事实」，而不是事务放弃。在这个映射定下来之前，本文不宣称 `TRDown.Living` 误拒了合法的 HTTP/2 执行。本轮也不建议改 SD 的 `Living`，不建议直接加 `Finished → Stopped`。

本轮最该记住的是三个必须分开的概念：**请求传输结束、响应消息结束、事务生命周期结束**。F306 分开了后两个，F305 要分开的是第一个与后两个。

## 四、F303：补齐完整性的否定证明

`XOneDec.completeb_ok` 只提供「布尔为真 ⇒ `Complete`」，所以 `HSH2Bound.gives_up_open` 的 `completeb1 = false` 还不是 `¬Complete`。本轮直接补上命题本身：

- `HSH2Bound.not_finished_going`：观察里只要有一条流，客户端写过、服务器读过，而服务器自己的响应记录还是 `Going`，就不满足 `XOne.Finished`。
- `HSH2Bound.gives_up_not_complete`：于是 `gives_up` 上**两种观察都 `¬Complete`**，不依赖布尔判据。

没有用 `XOne.prefix_not_safe`：它要求 `PrefixOK`（含 `Evidence`），本轮不需要那个前提。

还要如实说明：`HSH2Bound.no_reset_same_obs` 是**充分条件**（没有相关重置时两种观察相等），反方向没有证；本轮也**没有**证出两种投影给出不同最终安全判定的执行。

## 五、F304：重置条件的准确表述

`HSH2Cond.f_both_reset` 实际要求的是

$$SentReset_S(i) = SentReset_C(i)$$

即**双方发送重置的事实一致**：两端都发过算一致，**两端都没发也算一致**，只有单边发了才不满足。报告与 `theories/HSH2Bound.v` 的注释都已改正；它与「双方如何认定流已终止」之间，本轮不宣称一般性的严格蕴含。

## 六、F308：事务来源的结论范围

`HSH2Bound.origin_not_from_conns` 证明的是**连接观察不能决定 HF-X 的 `Right2`**。`TRDown.Made` 问的是上游连接编号、读取实例、所属事务与终局性四件事，两者之间**还没有**正式的对应定理。所以这里只能登记为：**已有不可恢复性证据，`Right2` 与 `Made` 的具体对应仍然 OPEN**。不为此启动新的元理论研究。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| 消息切分给出的流生命周期（形状） | **YES（一般）** | `HSH2Core.said_living`、`HSH2Core.phase_ends` |
| 切分与实际响应实例对应 | **OPEN** | F307，HS653 |
| 提取保持执行前缀 | **YES（执行前提下）** | `HSH2Core.subs_front` |
| 合法「答完再重置」落在事务放弃之外 | **条件 NO** | `HSH2Core.early_final_then_reset` ＋ `nothing_after_final`，映射未定 |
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

`theories/HSH2Core.v`（新建）：`sub_next`、`sub_phase_at`、`sub_phase`、`sub_phase_app`、`sub_phase_tale`、`step_open`、`step_close`、`ready_msg`、`ready_open`、`closed_b`、`subs_of`、`said_subs`、`subs_nil`、`subs_cons`、`subs_to`、`ends_cons`、`subs_front`、`living_parts`、`other_stream`、`said_living`、`phase_ends`、`subs_shape`、`no_tunnel`、`final_before_end_subs`、`reset_after_done_allowed`、`early_is_a_run`、`nothing_after_final`、`nothing_after_final_here`、`early_final_then_reset`。

`theories/HSH2Bound.v`（追加）：`not_finished_going`、`gives_up_not_complete`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2554 -->
