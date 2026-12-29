# HS-VI-B 第二组 HS647：条件记录对应与归属约束定理（原题「条件性一般安全定理」，按 F302 改定性）

> **F302 整改说明**：本轮证的是**条件下的记录对应**与**判据对归属键的约束**，不是安全性。`Faithful ⇒ SafeHF` 与 `Faithful ⇒ ¬Viol` 都**未证**，下文任何地方都不应读成这两条。`HSH2Cond.one_faithful`、`HSH2Cond.two_faithful` 只排除条件空真的风险，不构成一般安全定理的验收。P₃b 的陈述保留 `wfb` 前提。

HS641–HS646 把协议层的事实一条条证了出来。本轮（`theories/HSH2Cond.v`，新建）把它们合起来，形式只能是**条件性**的：条件逐条命名，每一条要么是已经证过的协议事实，要么是 HF 不负责的审计忠实性义务。按协调者转达的意见，一般定理统一用带控制事件的 `HSH2Stop.obs_wire`（按用户裁决，`HSH2Proj.obs_chrono` 保留为消息投影与既有证明的辅助接口；**注意** F300：两者的消息半边相同**不**蕴含判定相同，差别见 HS649）。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、条件：`HSH2Cond.Faithful`

| 字段 | 内容 | 来源 |
|---|---|---|
| `f_ccov` | 客户端自己的流都在 `ks` 里（从**执行**独立枚举，不是从被判定的观察里数出来的） | HS643 的 F288 `HSH2Proj.ccovers` |
| `f_scov`、`f_cov` | 服务器记录与客户端观察的覆盖标志都成立 | 执行上的计算事实 |
| `f_req` | 服务器在每条流上读到的请求事件，就是观察显示的 | E1，无残留 |
| `f_rsp` | 服务器在每条流上封出的响应事件，就是观察显示的 | E2，无残留 |
| `f_rst` | 两端对「这条流是否被重置」的记录一致 | 执行上的计算事实 |

每一条都是关于**执行**的陈述，在执行上可判定。

## 二、在这些条件下能证的

- `HSH2Cond.srv_is_ideal`：服务器自己的记录**逐分量等于** HCC-X 为那个观察构造的理想记录。
- `HSH2Cond.obs_is_ideal`：于是真实执行的观察就是它自己的理想观察，只是两边都标成 `FromHF`——而 `XOneH2.ideal_not_safehf` 说理想记录本身永远给不出 `SafeHF`。这正是「理想记录是一种假设，真实执行的记录是证据」这句话的形式版本。
- `HSH2Cond.attribution_forced`：**P₃b 的一般形式，保留 `wfb` 前提**。在任何执行上、观察良构时，任何把实际出现的键移离自己的归属函数都被判为违反；它说明的是**判据对归属键有识别能力**，不是「这条交换安全」。没有例子，没有固定的流号对——HS644 的 `aid_unique` 现在是它在 HS642 那条执行上的特例（`HSH2Cond.two_forced`）。`HSH2Cond.aid_keeps` 说恒等归属不在其中。
- `HSH2Cond.faithful_counts`：`f_req`、`f_rsp` **不是**对观察的假设。由 HS645 的一般前缀定理，只要某条流两边投影的消息事件条数相等，它们就成立，而条数是执行上的事实。
- `HSH2Cond.one_faithful`、`HSH2Cond.two_faithful`：条件不是空的，HS641、HS642 的执行都满足。

## 三、P₁、P₂、P₃ 分开记

| 性质 | 陈述 | 状态 |
|---|---|---|
| P₁ 消息交付到所属流 | `HSH2Origin.h2_stream_origin` | **YES（一般）** |
| P₂ 两端解释一致 | `HSH2Both.both_front`、`HSH2Both.normal_front` | **YES（一般，含两端独立配置）** |
| P₃a 响应由对端在对应流上生成 | `HSH2Src.resp_origin` | **YES（一般）** |
| P₃b 响应归属到相应请求实例 | `HSH2Cond.attribution_forced`（`Faithful ∧ wfb`） | **条件 YES，只到键这一级** |
| P₃c 生成来源确实是该事务 | — | **OPEN**，单条连接的执行语义里不可表述 |
| P₄ 局部对应组成一致的事务历史 | — | 未证，也不预先假定由 P₁∧P₂∧P₃ 推出 |

关于 P₃c 的范围，按 QA 线的核对更正：缺的是**单条连接的执行**（`HFXH2Wire.WRun`）里没有生成依据这项记录；HF-X 的代理层已经带着它（`HFXH2Front.h2_front` 的 `PGive`、`HFXH2Front.h2_origin`），所以 P₃c 应当陈述在 `HFXProxy.PRun` 上，并且仍需作为代理的义务去证或明写为条件；源站不是代理时，依据哪条请求生成仍然只有流号，交由实现差分模型承担。

## 四、为什么没有无条件的 `Safe`

`XOne.Complete` 要的 `Evidence` 与 `Finished`，内容是记录完整性、每条写出的实例都被取走或被中止、收全响应的事务有最终响应等等。在任意执行上，这些是**那条执行的事实**，不是协议的推论。本轮没有把它们藏进一个叫「安全」的假设里：条件写在 `Faithful` 里，能推的就推，不能推的就登记。

所以执行域的判定仍然是：`∃e∈D, Safe(π(e))` 为 YES（HS643 的两条见证），`∀e∈D, Safe(π(e))` 与 `∀e∈D, ¬Viol(π(e))` 仍然 OPEN；本轮把后者**在 `Faithful` 之下**推进到了「任何非恒等归属都判违反」这一条（即归属方向上不会漏判），其余分量仍缺。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| P₂ 逐流事件前缀一致 | **YES（一般）** | `HSH2Both.both_front`、`HSH2Both.normal_front` |
| P₃b 归属唯一（键一级） | **条件 YES（`Faithful ∧ wfb`）** | `HSH2Cond.attribution_forced` |
| `∀e∈D, Safe(π(e))` | **OPEN** | `Evidence`、`Finished` 的其余分量 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上，归属方向已闭合 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | 还没有落在判据上的执行 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Cond.v`（新建）：`Faithful`、`map_in`、`srv_is_ideal`、`obs_is_ideal`、`attribution_forced`、`aid_keeps`、`faithful_counts`、`one_faithful`、`two_faithful`、`two_forced`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Cond HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2513 -->
