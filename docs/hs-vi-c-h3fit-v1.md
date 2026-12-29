# HS-VI-C／HS660：第一条双向 QPACK 合规的完整 HTTP/3 交换

本轮的文件是 `theories/HSH3Fit.v`（47 条）。上一轮评审把「同时满足完整 HTTP 交换和双向 QPACK 合规的非空执行域」定为本轮最重要的里程碑，本文件给出这条执行，并把执行域里的 `CountWindow` 前提去掉。结论只针对形式化协议模型。

## 一、执行 `HSH3Fit.fit_t`（50 个事件）

两端各开三条单向流，加一条请求流：

| 流 | 谁开 | 类型 | 内容 |
|---|---|---|---|
| 10 | 客户端 | 控制（0） | SETTINGS：`QPACK_MAX_TABLE_CAPACITY = 128`、`QPACK_BLOCKED_STREAMS = 1` |
| 11 | 服务器 | 控制（0） | 同上 |
| 2 | 客户端 | 编码器（2） | Set Capacity 128，插入 `:authority: a`、`:path: //`（都带静态表名引用） |
| 6 | 客户端 | 解码器（3） | Section Acknowledgement 0 |
| 3 | 服务器 | 编码器（2） | Set Capacity 128，插入 `content-length: 2` |
| 7 | 服务器 | 解码器（3） | Section Acknowledgement 0 |
| 0 | 客户端 | 请求 | HEADERS（块 `qblk`）＋ FIN；服务器回 HEADERS（块 `rblk`）＋两个 DATA ＋ FIN |

容量 128 是算出来的，不是挑的：QPACK 的条目大小是「名字＋值＋32」，`:authority: a` 占 43、`:path: //` 占 39，合计 82，容量 64 装不下两条，第二条插入会把第一条挤掉，于是 `Before 1` 无法解析。

请求块 `qblk = 03 00 d1 d7 81 80`：Required Insert Count 编码为 2（即 RIC = 2）、Delta Base 0，然后四行——静态 17（`:method: GET`）、静态 23（`:scheme: https`）、动态 `Before 1`、动态 `Before 0`。`HSH3Fit.request_block_decodes` 机证三件事：块过 `HFQpackWire.parse_section`；对**空表**解码给出 `Wait`；对读完两条插入后的表解码给出**恰好** `HFH3Examples.query`。响应块 `rblk = 02 00 d9 80` 同理给出 `HFH3Examples.answer`（`HSH3Fit.response_block_decodes`）。

## 二、两端都把自己的两个角色演全

`HSH3Fit.fit_writes_client`、`fit_reads_server`、`fit_writes_server`、`fit_reads_client`：四条 `HFXH3Plays.Out`／`In_` 派生，容量都是 128，允许一条被阻塞的流。这是本轮和 HS657、HS658 的分界：那两轮的块只到帧层（F316、F319），这里每一条编码器指令都过 `HFQpackState.update`，每一个字段块都过 `HFQpackState.emit`（写方）与 `HFQpackDecode.decoder_step`（读方）。

加上另外四项义务，两端各自满足 `HFXConform.H3Conforms`（`HSH3Fit.fit_client_conforms`、`fit_server_conforms`）：

- `fit_announces_client`／`fit_announces_server`：各自在自己的控制流上宣告解码容量 128（`HFXH3Cap.Announces`，经 `HFH3ControlSettings.send_settings`）。
- `fit_adopts_server`／`fit_adopts_client`：各自把对端宣告的 128 装进自己的编码器（`HFXH3Cap.Adopts`，经 `HFH3ControlSettings.process_settings`）。所以「两端最大容量相同」这件事在这条执行里是**从 SETTINGS 推出来的**，不是陈述里对齐的参数。
- `fit_one_control_client`／`fit_one_control_server`：各自只有一条控制流（`HFXConform.OneControl`，对任意流号都成立，不是只核对了用到的那几条）。
- `fit_announces_blocked_client`／`fit_announces_blocked_server`／`fit_adopts_blocked_client`／`fit_adopts_blocked_server`：阻塞预算也接上了 SETTINGS，见下一节。
- `fit_final`：两端都不在放弃过的流上读字段段（`HFXH3Joint.Final`）。这条执行没有取消，所以这项义务是空着成立的；它为什么必须在域里，见 `HFXH3JointEx.jx_diverge` 的反例。

## 二甲、阻塞预算（F332、F333）

这一项是评审查出来的，不是本轮原本想到的。`SETTINGS_QPACK_BLOCKED_STREAMS`（标识 7）的默认值是**零**（RFC 9204 第 5 节），编码器必须始终遵守这个上限（第 2.1.2 节）。本轮的见证**刻意**制造了一条被阻塞的流，而四条 `Out`／`In_` 派生用的阻塞额度是 1，所以这条执行必须宣告它，否则它恰恰不合规。两端的 SETTINGS 因此写的是 `[(1, 128); (7, 1)]`。

更要紧的是，`HFXConform.H3Conforms` 把容量绑到了 SETTINGS，却把阻塞额度留成**存在量词**：

```
H3Conforms w t c d := (∃ p q b o, Out p q c b w t o) ∧ (∃ p q b i, In_ p q d b w t i) ∧ …
```

于是「两端都满足 `H3Conforms`」并不排除一端阻塞了对端从未允许的流。这个缺口在合规条件的**组装层**，不在 `default_value`（HF 对参数 7 的默认值写的是零，是对的）。按裁决，这一项登记给 HF（F333），HF 已经补成 `HFXBudget.H3Budgeted`，本文件直接用它：

```
H3Budgeted w t c b d e :=
  (∃ p q o, Out p q c b w t o)        (* 编码器：容量 c 与额度 b，都是采纳来的 *)
  ∧ (∃ p q i, In_ p q d e w t i)      (* 解码器：容量 d 与额度 e，都是自己宣告的 *)
  ∧ Final w t ∧ OneControl w t
  ∧ (∃ sid, AnnouncesBoth w sid t d e) ∧ (∃ sid, AdoptsBoth w sid t c b)
  ∧ EarlyStatic w t
```

HS 侧要补的三项都证了：`HSH3Fit.fit_says_both_client`、`fit_says_both_server`（宣告 128 与 1）、`fit_takes_both_client`、`fit_takes_both_server`（采纳同样两项），以及 `EarlyStatic`——在读到对端 SETTINGS 之前，一端作为编码器只能在容量 0、额度 0 下写。这一条在本执行上成立，是因为两端在那之前只写了自己的控制流：`HSH3Fit.fit_early_writes_server`、`fit_early_writes_client` 给出两条前缀上的 `Out p q 0 0`，再由 `HFXBudget.early_until` 推到每一条更早的前缀（`HSH3Fit.fit_early_server`、`fit_early_client`）。所以执行被切成 `fit_hello`、`hear_q`、`fit_mid`、`hear_a`、`fit_body` 五段，切点正是两端各自读完对端 SETTINGS 的那一刻。

`HFXBudget.budgeted_conforms` 证明 `H3Budgeted` 蕴含 `H3Conforms`，所以 HF-X 原有的全部结论照旧可用。

**措辞上的界限**：本文件说的「合规」始终是形式化模型里那几项义务。两份 RFC 要求的比 `H3Budgeted` 多（0-RTT 就不在其中），所以这条执行不等于在每一方面都符合 RFC。

## 三、执行域 `HSH3Fit.H3Fit`：`CountWindow` 前提消失（F327）

```
H3Fit t s c b d e :=
  H3Dom t s                              (* HS655 的纯 HTTP/3 执行域 *)
  ∧ H3Budgeted AtClient t c b d e        (* 客户端：编码器 (c, b)，解码器 (d, e) *)
  ∧ H3Budgeted AtServer t d e c b        (* 服务器：编码器 (d, e)，解码器 (c, b) *)
```

与 HS659 的 `HSH3Same.H3Both` 相比，`HFXH3Plays.CountWindow` 不再是前提。容量与阻塞额度都按协议的样子交叉出现：一端当编码器用的，正是另一端当解码器宣告的。

- `HSH3Fit.fit_consistent_both`：域内两个方向都满足 `HFXH3Life.Consistent3`——每条 lane 上读到的单元是写出单元的开头，而且读方交付的每个字段段的字段，正是写方认定该帧携带的字段。走的是 HF-X-VIII 的 `HFXConform.h3_both`。
- `HSH3Fit.fit_window`：窗口本身成了**结论**。两个方向各自的 `CountWindow` 由 `HFXH3Joint.count_window` 加 `HFXH3Joint.back_of` 推出，用的只是两端的读写合规与 `Final`。

这正是上一轮评审第二节指出的路线：HF-X-VII 已经把所需的证明全部备好，HS 只需接上。

## 四、交付的因果：来源落在交付之前（F329）

`HSH3Fit.fit_origin_server`、`fit_origin_client`：若执行在某处发生一次交付

```
t = t₁ ++ XDec r (Deliver sec fs f) j :: t₂
```

则在**前缀 t₁** 里，写方已经在 `stream sec` 这条流的第 j 个位置上，作为 HEADERS 帧写出了这个字段段，并认定它携带的字段恰好是 `fs`。HS659 的 `fields_as_declared` 只把这个帧放在整条执行里的某处，本轮把它放在交付发生之前。基础是 `HFXConform.h3_origin`。

这条直接服务于 SD-2.0 的两个不同问题：整条通信历史是否一致（`Consistent3`），以及当时作出的解释是否已经有充分依据（本条）。为此没有引入任何新的安全定义。

在这条执行上两次交付都验到了：`HSH3Fit.fit_request_origin`（第 24 个事件是服务器交付 `query`）与 `fit_response_origin`（第 45 个事件是客户端交付 `answer`）。

## 五、阻塞与解除阻塞（F330）

`HSH3Fit.fit_blocks_then_delivers` 把顺序钉在执行上：第 18 个事件是服务器读 HEADERS 帧，第 22、23 个事件才是读那两条插入，第 24 个是交付。读帧那一刻表里还没有被引用的条目，`HFQpackSection.decode_section` 给的是 `Wait`——这就是 RFC 9204 的阻塞；读完插入后同一个字段段解码出 `query`。所以阻塞是执行走出来的，不是本文件断言的。

`HSH3Fit.fit_acknowledges`：两个字段段的 RIC 都不为 0，`HFQpackDecode.acknowledge` 要求确认，两端都在自己的解码器流上把 Section Acknowledgement 写了出去（`In_` 的 `In_sfeed` 分支要求欠下的反馈按顺序写，所以这件事也在合规性里）。取消之后的读取义务就是第二节的 `fit_final`。

## 六、非空性：一条完整交换（F328）

`HSH3Fit.fit_is_a_pair`：`fit_t` 落在本轮的域 `H3Fit fit_t s 128 1 128 1` 里。`HSH3Fit.fit_compliant_exchange` 把本轮的全部验收项合成一条（22 个合取）：

- 域内（`H3Fit`）、两端各自合规（两条 `H3Budgeted`）、容量与阻塞额度两向的宣告与采纳（四条）、两个方向解释一致（两条 `Consistent3`）；
- 请求块解析、阻塞、解码为 `query`，响应块解码为 `answer`；
- 四条记录都是请求流的单元记录（`HFXH3Units.Units`，流 0 的两端四条）；
- 两端的帧记录相等（`HSH3Inst.heard_frames` = `said_frames`，两向）；
- 两端都写了 FIN；
- 两条记录读成消息事件后构成 HF 的一次交换（`HFH3Lifecycle.exchange`，取自 `XH3.stream0`）。

和 HS657 的 `one_request_carried_whole` 相比，多出来的正是 QPACK 这一层：同样的一次交换，这次两端真的在编码和解码。

## 七、本域的三项固定报告

执行域：`H3Fit t s c d`。

- `∀e∈D, Safe`：**OPEN**。`XRun` 上仍然没有定义安全判据。
- `∀e∈D, ¬Viol`：**OPEN**。同上。
- `∃e∈D, Gap`：**OPEN**（照 F315 的裁决登记）。

## 八、本轮**没有**建立什么

- **同一字段段至多交付一次（F331）仍是 OPEN。** `HSH3Same.delivery_unique` 说的是同一位置的两次交付携带相同字段，不排除同一位置被交付两次。要真正排除，需要对 `HFXH3Plays.In_` 的待决队列 `i_src` 立不变式：每条流上的位置严格递增、`take_src` 取的是最早的一个，因而已交付的位置不会再出现。本轮没有做这条归纳。
- **异质并发见证还不是 QPACK 合规的。** HS658 的 `theories/HSH3Two.v` 是帧层与解析层的（F319），给那条反序执行配上合规的编解码是下一步。
- **归属仍未建立。** 服务器为什么把这条响应写进这条流，不在 `XRun` 里（F311、F312）。本轮证的是「交付的字段就是写方认定的字段」，不是「这条响应是为那条请求生成的」。
- **读方何时认定消息完整仍没建模。** FIN 只进写方状态；公共结束事件按 SD-2.0 的 F32 由 HF 线补齐（`RecvFin` 与 `DeclareEnd` 分开），HS 的消息切分（F309）等它落地。
- **容量与额度只验了一组数。** 执行里四个容量都是 128、四个阻塞额度都是 1；`H3Fit` 的陈述允许两个方向不同（`c`、`d`、`nc`、`nd`），但非空见证只给了相等的一组。
- **0-RTT 不在范围内。** `H3Budgeted` 与 `EarlyStatic` 说的是没有 0-RTT 的连接；客户端凭记忆的参数抢先使用动态表这一类情形本轮不覆盖。
- **阻塞状态与执行的对应还差一层（F334）。** `fit_blocks_then_delivers` 把事件次序和两个表状态并列陈述，没有从读方的 `In_` 前缀派生出「读 HEADERS 时驻留表就是初始表」「读完两条插入后驻留表就是 `tAP`」。这一项放在后续 PR。
- **不是完整的 RFC 合规声明。** 见第二甲节末尾。

## 九、下一轮

HS661：把 F331 做成定理（`i_src` 的队列不变式：同流位置严格递增、交付即出队、已交付位置不回队、放弃后不再交付），并给异质并发、反序完成的执行配上双向 QPACK 合规（新的见证同样要宣告阻塞额度）。F334 与 HF 的 F333 各自登记。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Fit HSH3Inst HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2719 -->
