# HSD-II：HTTP/1.1、HTTP/2 接入冻结 SD 2.0，空闲 408 的单连接判定

本阶段接在 HSD-I（[`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)）之后，按用户在 PR 1009 评审中排定的次序（2026-12-30）完成 HSD-II-A、HSD-II-B、HSD-II-C，HSD-II-D 只给出定义的方案。只用已有定理与已有执行，不修改冻结定义，不引入公理（四个主定理的 `Print Assumptions` 都是 “Closed under the global context”）。

| 任务 | 文件 | 主定理 | 结论 |
| --- | --- | --- | --- |
| HSD-II-A | `theories/HSDOne.v` | `HSDOne.one_core`、`HSDOne.rfc_core` | HTTP/1.1 的每条 HF 执行上，冻结 SD 2.0 的核心成立当且仅当没有失步；同时覆盖边界承诺与无来源消费 |
| HSD-II-B | `theories/HSDIdle.v` | `HSDIdle.idle_verdict` | 评审要求的五项都有定理；用户已复验通过（2026-12-30）：形式化模型上 HTTP/1.1 的 MUST、SHOULD 两格为 NO；完整 RFC 合规域上，HSD-F05、F09 关闭后也归档为 NO（第二节 2.4、2.5，含四项限定） |
| HSD-II-C | `theories/HSDTwo.v` | `HSDTwo.h2_core` | 冻结的 HTTP/2 单连接等价式在 `HSH2Origin.H2Normal` 的每条执行上成立 |
| HSD-II-D | 本文第四节 | — | 两个方向的接收方域与谓词：只有定义方案，未写成 Rocq |

## 一、HSD-II-A：HTTP/1.1 接入冻结的 SD 2.0

### 1.1 冻结目标在 HTTP/1.1 上是什么

`TRUnits.Desync_u` 是 `Desync` 加上无来源消费 `D_unsourced`。冻结的九种组合在 HTTP/1.1 一侧把取用单位 `took_dn`、未发送单位 `unsent_dn` 都定为空（`TRFreePair.took_dn`、`TRFreePair.unsent_dn`），理由是 HTTP/1.1 上取用的内容都有来源（`TRUnits1.sourced1`；见 `docs/sd2-x.md`）。本文沿用这个实例，不另造：

```
Src1 t    := With_units (TRPledge.Wire_ (std d) c d t) Took1 Unsent1      (HSDOne.Src1)
Desync1 t := Desync_u  (TRPledge.deeds_ (std d) c d t) Took1 Unsent1      (HSDOne.Desync1)
Took1 = Unsent1 = False
```

`Wire_`、`deeds_` 是带接收方边界承诺的事实与行为，所以 `Desync1` 同时含边界承诺与无来源消费两部分。

### 1.2 路线与定理

| 步 | 已有定理 | 本文 |
| --- | --- | --- |
| HF 运行到事件 | `HFXRun.xlift`（`xlift_from` 的推论） | `HSDOne.events` |
| 事件即 HF 读取规则下的执行，规则 `Solid` | `QARead.run_std`、`QABound.solid_std` | `HSDOne.std_run` |
| 执行满足 `Shape` | `TRShape.run_shape` | `HSDOne.one_shape` |
| 含承诺的等价式 | `TRPledge.pledged_core` | — |
| 加入无来源单位 | `TRUnits.units_core` | `HSDOne.one_core : XRun c d t b → (Core (Src1 t) ⇔ ¬Desync1 t)` |
| 为什么无来源单位为空 | `TRUnits1.sourced1`、`TRUnits1.asked1` | `HSDOne.one_sourced`（对含承诺的全部行为）、`HSDOne.one_asked` |
| 两种写法相同 | `TRUnits.desync_u_is` | `HSDOne.desync1_is : Desync1 t ⇔ Desync (deeds_ t)` |
| HS 的执行域 | `HSClose.jpathg_jrun` | `HSDOne.run_core`、`rfc_core`（`ExecRfc`）、`both_core`（`DomBoth`）、`keep_core`（`DomKeep`）、`should_core`（`DomShould`） |

**两个核对点的结果。** 评审 HSD-F03 要求核对 `deeds1` 与 `deeds_` 上的 `Used`：`deeds_` 是 `deeds1` 再加上承诺带来的 `Got true a (a+n) true`，没有新的 `Used`，所以 `sourced1` 直接覆盖含承诺的全部行为（`one_sourced` 的证明就是这一点）。HS 的四个域都从 `jfresh` 出发（`JPathG` 的 `JG_here`），`xlift` 适用。

**这一节不说什么。** 它确定了 YES／NO 判定的命题是哪一个，没有判定任何一格。L3 因此不再为空：HTTP/1.1 的每条 HS 执行都有一条事件列表，冻结的等价式在其上成立。另外，事件列表由 `xlift` 给出存在性；同一条 HF 运行可能对应不止一条事件列表，定理对每一条都成立。

## 二、HSD-II-B：空闲 408 的单连接判定

### 2.1 执行

`TRNeed.stray_`（SD-2.0-X-A 已有，不是新构造）：客户端 `HFMultiEx.cl2` 开始并写出一个 GET；服务器 `HFMultiEx.origin_idle` 什么也没读到，因空闲写出 408（`Connection: close`），此后只剩关闭（`WLast`，还没有关闭动作，见 HSD-F09）；408 到达客户端，客户端把它读作这个请求的响应。

### 2.2 评审要求的五项

| 项 | 要求 | 定理 | 说明 |
| --- | --- | --- | --- |
| 1 | 单连接执行可达 | `HSDIdle.stray_xrun`、`stray_jrun` | 一条 `XRun`，从 `jfresh` 出发，只有一条连接 |
| 2 | 双端满足对应的合规要求 | `HSDIdle.stray_both`、`stray_rfc` | 运行在 `HSBoth.DomBoth` 中（双端 `Should`，`ExecRfc` 的 RFC 义务，没有额外策略），因而也在 `HSHccFix.ExecRfc` 中。`HSDIdle.rfc_path`：服务器没有拒绝记录的运行都是 `ExecRfc` 的路径，因为 `HFLimits.RefusalStep` 只约束拒绝记录 |
| 3 | 冻结的独立失步定义成立 | `HSDIdle.stray_desync1`、`stray_not_core` | `Desync1`（即 `Desync_u`，含承诺），由 `TRNeed.stray_desync` 推出；核心因此不成立 |
| 4 | 不依赖代理 | 同第 1 项 | 执行里没有中介；`TRKindEx.idle_astray` 的代理见证不再需要 |
| 5 | 失步来自实际使用 | `TRNeed.stray_desync` 的三条行为；对照 `TRNeed.unread_fine` | 失步是 `DA_none`：服务器在没有遇到任何请求时作出这条响应（`H_unasked`），客户端把其中的单位用作请求 0 的答复（`H_used`，来自客户端的读取）。同一执行去掉客户端的读取（前 6 个事件），按 `TRDesync` 的行为没有失步 |

`HSDIdle.idle_verdict` 把五项写在一个陈述里。

### 2.3 规范判定还差什么

第 2 项证明的是：这条执行属于 HS 的 MUST 域与 SHOULD 域的模型（`ExecRfc`、`DomBoth`）。它是否属于 RFC 的 MUST 域与 SHOULD 域，还取决于 HF 的客户端在这一点上是否忠实于 RFC：

- **RFC 9112 §9.2。** 关联的 MUST（第二段）只针对有多个未答请求的客户端；没有未答请求时的 MUST NOT（第三段）也不适用，因为这里恰有一个未答请求。把 408 关联到这一个请求，依据是第一段的次序对应（没有 BCP 14 关键词）。没有条文要求客户端拒绝把它当作响应。
- **RFC 9110 §15.5.9。** 条文明确考虑了“客户端有请求尚在传输中”的情形，允许它重发（MAY），并说当前连接可能因请求边界丢失而不可再用。这说明标准预见到这种竞争，但没有规定客户端不得把 408 用作那个请求的响应；重发是 MAY，不是义务。
- **RFC 9112 §9.5。** 服务器超时 SHOULD 优雅关闭。执行里的服务器写出 `Connection: close`，没有违反；执行停在关闭之前，含实际关闭动作的延伸见 HSD-F09（[`hs-domain-f05-v1.md`](hs-domain-f05-v1.md) 第四节）。

### 2.4 用户的规范裁决（2026-12-30）

用户认可上面的解释，并修正了论证依据：**不能仅凭条文没有 BCP 14 关键词就推断行为被允许**，RFC 8174 明确说明规范性文本可以不使用这些关键词。裁决的依据是三项的组合：

1. HTTP/1.1 明确采用顺序关联：没有请求标识符，靠响应到达的次序与请求的次序对应（RFC 9112 §9.2 第一段）；
2. 客户端收到 408 时恰有一个未答请求，所以零未答请求时的 MUST NOT（§9.2 第三段）不适用，多个未答请求时的 MUST（§9.2 第二段）也不适用；
3. 408 的规范语义允许在途请求存在，重发是 MAY（RFC 9110 §15.5.9），客户端没有必须重发、不得使用的义务。

因此“恰有一个未答请求的客户端把空闲 408 关联到这个请求”属于 RFC 允许的行为，这条执行可以进入 MUST 域与 SHOULD 域。不需要证明所有合规客户端都这样处理：否定全称安全命题，只需要一条合规反例。

| 版本 | MUST 域 | SHOULD 域 | 接收方域 |
| --- | --- | --- | --- |
| HTTP/1.1 | 见下表 | 见下表 | OPEN（第四节） |

归档状态（2026-12-30；第二行在 HSD-F05、F09 关闭后由用户批准升级）：

| 执行域 | MUST | SHOULD |
| --- | --- | --- |
| `ExecRfc`／`DomBoth` 形式化模型 | **NO** | **NO** |
| 原批准解释下的完整 RFC 合规域 | **NO** | **NO** |
| 所有规范解释的统一结论 | OPEN | OPEN |

用户批准了规范解释，并复验了五项定理（`HSDIdle.idle_verdict` 及其依赖，含 `Took1`、`Unsent1` 定为 `False` 与冻结的 `TRFreePair` 一致），模型上的两个 NO 正式验收。完整 RFC 合规域上的两个 NO 依据的见证是 `HSDClose.closed_`，不是本节的 `stray_`；归档附带四项限定，见 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md) 第六节。

**这项 NO 的确切含义。** 它否定的是 $\forall e\in Exec_{\mathrm{RFC}}^{H1},\ \neg Desync_{2.0}(e)$：HTTP/1.1 的标准合规义务，即使连 SHOULD 级建议一起遵守，也不足以排除 SD 2.0 定义的全部事务归属失步。它与 SD 1.0 请求边界方向的已有安全定理可以同时成立。三个结论必须分开：

| 结论 | 这条见证是否支持 |
| --- | --- |
| HTTP/1.1 存在标准允许的 SD 2.0 失步 | 支持 |
| HTTP/1.1 存在请求走私 | 不支持：失步在响应的归属上；这条执行上核心只有 `k_stray` 一项不成立（`TRNeed.stray_only`），请求的边界没有不一致 |
| 某个真实实现存在可利用的漏洞 | 不支持：本项目不在真实软件上复现 |

### 2.5 HSD-F05：标准级归档前的合规核对

复验时用户发现 `TRNeed.stray_` 的报文没有满足 HF 模型之外的几项 RFC 义务：

| 规范 | 要求 | 当前见证 |
| --- | --- | --- |
| RFC 9110 §6.6.1 | 有时钟的源站 MUST 为 4xx 生成 Date | 没有 Date |
| RFC 9110 §8.3 | 已知媒体类型时 SHOULD 生成 Content-Type | 没有 Content-Type |
| RFC 9110 §10.1.5 | 除非特别配置，SHOULD 发送 User-Agent | 请求没有该字段 |
| RFC 9110 §15.5 | 4xx 响应 SHOULD 说明错误及其是临时还是永久 | 正文只有 `hello` |

整改已完成：`HSDIdle2.idle2_` 满足这四项，`HSDClose.closed_` 再补上 RFC 9112 §9.6 的关闭义务（HSD-F09），竞争时序与失步机制不变。两项都已关闭，见 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md)。

### 2.6 下一步：额外条件

答案为 NO，HS 还要回答需要什么额外条件。用户要求区分两件事：

- **排除这一条反例**：例如服务器不在可能有请求在途的连接上写出空闲 408，或客户端对 408 只重发、不使用。这类条件只需证明它让 `stray_` 这样的执行不再可达或不再失步。
- **排除整个执行域里的全部失步**：在 `ExecRfc` 加上某个条件之后，证明 $\forall e,\ \neg Desync_u(e)$。只有它才回答“附加什么条件可以得到安全保证”。

已知的一个起点：按 `TRBook.enter`，服务器的记录中“为无请求而作”的位置（`bk_back` 中的 `None`，`TRDesync.H_unasked` 的来源）只在服务器不取用任何字节的 `XsTake` 上产生，即空闲记录或缓冲为空时的拒绝。本阶段只登记这两项任务，不证明。

## 三、HSD-II-C：HTTP/2 接入冻结的 SD 2.0

`TRUnits2.src2_core : Core (Src2 t) ⇔ ¬Desync2 t` 对任意 `t : list iev` 成立，不带前提；`H2Normal` 用的是同一个事件类型。`HSDOne` 的对应物是 `HSDTwo.h2_core : H2Normal pol limit t s L → (Core (Src2 t) ⇔ ¬Desync2 t)`。`Desync2` 已含无来源消费（`TRUnits.Desync_u` 在 `TRFreeRun.free_deeds` 上）。不经过代理的九种组合，也不需要 `HFXH2Into.into_run`。

`HSDTwo.h2_unsourced_written`：在域内，读者取用的单位都在对端写出的字节范围之内（`TRUnits2.took_written2`）；它是否在某条消息里，正是 `Desync2` 问的。

这只确认等价式适用；HTTP/2 的三格仍是 OPEN。

## 四、HSD-II-D：两个方向的接收方域（定义方案）

HSD-I 第一节约定 2 把接收方域分成两个方向。下面是按现有模型可以写出的定义；都还没有写成 Rocq，也没有证明任何结论。

| 版本 | 服务器接收请求 $Exec_{\mathrm{RECV\text{-}S}}$ | 客户端接收响应 $Exec_{\mathrm{RECV\text{-}C}}$ | 阻碍 |
| --- | --- | --- | --- |
| HTTP/1.1 | 服务器一侧 `SRun`，到达字节任意（`W_arrive`），服务器 `Should` | 客户端一侧，响应字节任意 | `XRun` 要求两端都走 HF 的步骤，对端任意的执行需要新的事件模型（HSD-H1-11）；冻结的 `deeds1` 由两端的事件给出 |
| HTTP/2 | `IRun t s ∧ Behaves … Server t (L Server)` | `IRun t s ∧ Behaves … Client t (L Client)` | 可直接写出（HSD-H2-09）；`src2_core` 不带前提，所以等价式照样适用 |
| HTTP/3 | 服务器一侧 `H3Budgeted`，客户端任意 | 反之 | 可直接写出（HSD-H3-12）；HTTP/3 的等价式要求 `TRExact3` 的三项，对端任意时须重新核对 |

谓词 $D_{\mathrm{recv}}^{S}$、$D_{\mathrm{recv}}^{C}$：取冻结 `Desync_u` 中只涉及该接收方取用的那部分（无来源消费、后续消费、归属与状态），不把“对端不合文法”算作失步。HSD-X-05（MUST 域上 `Desync_u` 与它们的关系）仍然待证。

## 五、对总表的影响

| 版本 | MUST 域 | SHOULD 域 | 接收方域 | 最高层 |
| --- | --- | --- | --- | --- |
| H1 | **NO**：模型上，以及原批准解释下的完整 RFC 合规域（四项限定见 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md) 第六节）；所有规范解释的统一结论 OPEN | 同左 | OPEN | L3：冻结等价式对每条执行成立（`HSDOne.rfc_core`） |
| H2 | OPEN | OPEN | OPEN | L3：`HSDTwo.h2_core` |
| H3 | OPEN | OPEN | OPEN | L4，判定由 HS670 给出 |

## 六、本地检查

`dune build theories/HSDOne.vo theories/HSDTwo.vo theories/HSDIdle.vo` 通过；四个主定理 `Print Assumptions` 为 “Closed under the global context”。完整检查由 GitHub 运行。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDIdle HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3077 -->
