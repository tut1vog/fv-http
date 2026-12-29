# HS-VI-C／HS668：消息实例切分（F337，部分解决）

本轮的文件是 `theories/HSH3Msg.v`（11 条）。**F337 按本轮评审只算部分解决**：一般的读方消息实例切分还没有建立，待办列在第七节（F347–F350）。F337 留下的问题是：两段不同的字节是两个读取单元实例，但它们是不是**同一条 HTTP 消息**，要由消息语法和实例切分来决定——而「实例切分」此前在 HS 线里一直没有定义。HTTP/3 里这件事不用猜：`HFH3Frames.step` 已经规定了一个方向上允许的形状，本轮把这个形状证出来，再用它说清楚读方手里的实例是什么。结论只针对形式化协议模型。

## 一、一旦这个方向开始带消息，后面只能是主体

`HSH3Msg.content_pieces`：若 `HFH3Frames.consume d (Content is h bs) evs = Some (Content is' h' bs')`，则 `is' = is`、`h' = h`、`bs' = bs ++ datas evs`，并且 `heads evs = []`。

也就是说：**这一段里读到的 DATA 载荷恰好就是这条消息的主体片段，按原顺序，中间不会夹进任何字段段**。拦住字段段的是 `HSH3Msg.ended_stays`——一个方向一旦结束（读到 trailer），就再也回不到「带着消息」的状态，所以在同一条消息内部读到第二个字段段不可能还停在 `Content`。

## 二、一个方向的事件如何切

`HSH3Msg.await_content`、`HSH3Msg.one_instance_per_direction`：若 `HFH3Frames.scan d evs = Some (Content is h bs)`，则**存在**这样的切分（唯一性本轮没有给出定理，见第七节 F348）

```
evs = a ++ Headers h :: c
```

其中 `heads a` 全是中间响应段（每个都满足 `HFH3Frames.next_is_interim d`，而 `is = heads a`），`Headers h` 是这条消息的首个字段段，`c` 里一个字段段都没有、它的 DATA 载荷正是 `bs`。

于是「哪些读取单元构成这条消息」在模型里有了答案：**首个字段段那一次读取，加上它之后、这个方向结束之前的那些 DATA 读取**。中间响应段（1xx）归在消息之前，不属于主体；PUSH\_PROMISE、未知帧与被允许的扩展帧不改变切分。

## 三、读方自己的实例

`HSH3Msg.delivered_heads w sid t` 是读方在这条流上**交付**出来的字段列表，`HSH3Msg.heard_data w sid t` 是它在这条通道上读到的 DATA 载荷，`HSH3Msg.reader_instance` 把两者合成一对。和第二节的切分对照着看：写方那一侧的实例由它写出的事件决定，读方那一侧的实例由它**交付了什么、读到了什么**决定——这是两件事，本轮把它们分别写出来，再在见证上比较。

**这个定义还不能当作一般的事实来源（F347）**：它把字段列表与 DATA 列表并排放着，**丢掉了两类事件之间的相对位置**。HS660 自己的执行就是例子——客户端先读 HEADERS、再读两个 DATA，最后才交付解码后的响应字段，所以既不能按交付时间重排消息，也不能从这一对里读出读取顺序。要把读方实例用作 SD 2.0 的一般事实，还得用 HS664 的读取位置 `j` 把字段段放回它原来的读取位置、保留 DATA 的读取位置，并把「字段实际交付的时间」与「消息结构」分开记。

## 四、三条见证：读方实例就是写方实例

| 执行 | 流 | 写方装出的实例 | 读方的实例 |
|---|---|---|---|
| `HSH3Fit.fit_t`（HS660） | 0 请求 | `Content [] query []` | `([query], [])` |
| 同上 | 0 响应 | `Content [] answer [B "a"; B "b"]` | `([answer], [B "a"; B "b"])` |
| `HSH3Mix.mix_t`（HS663） | 4 请求 | `Content [] q2 []` | `([q2], [])` |
| 同上 | 4 响应 | `Content [] a4 []` | `([a4], [])` |

`HSH3Msg.fit_instances`、`HSH3Msg.mix_instances`、`HSH3Msg.mix_instances_are_the_writers`、`HSH3Msg.reader_instances` 给出这四行。每条流上都只有一个首个字段段、没有多余的字段段，所以**没有哪条流上的两次读取被切成两条消息，也没有两条流的读取被并成一条**。

## 五、被取消的流：写方装得出实例，读方一个也没有

`HSH3Msg.cut_zero_no_instance`：在 HS666 的取消执行里，客户端在流 0 上写出的事件照样装配成 `Content [] query []`——**写方那一侧的实例是完整的**——而服务端在流 0 上 `delivered_heads = []`，一个实例都没有；与此同时流 4 两侧的实例齐全。

这是两层分开得最清楚的一处：**写方的字节装配成了一条消息，读方在那条流上一个字段段都没有交付**。严格说，本轮证明的是 `delivered_heads AtServer 0 cut_t = []`（配 `reader_instances` 的 `([], [])`）——**「读方没有消息实例」这件事本身还没有谓词**，要到 F350 才会定义，那时也要保留「读过字节、持有待决字段段」这些事实。

**要登记为 SD 2.0 事实提取的约束**：把 HS666、HS667 与本轮合起来看，同一条执行上客户端写出了完整请求并发了 FIN、服务器读了 HEADERS、字段段进了待决队列、解码在等动态表、服务器放弃了这条流，而服务器既没有交付请求字段也没有写出响应。于是

```
WriterComplete(i) ⇒ ReaderDelivered(i)
```

这条无条件蕴涵**不成立**：发送、读取、解码交付、消息接受、事务处理必须分别建模。要注意这只否定了无条件的蕴涵——**取消本身是不是失步，仍要按 SD 2.0 独立判断**，本轮不作结论。它对寻找潜在漏洞的提示是：任何「按写方实例来归属」的推理，在取消、放弃或阻塞之后都不成立。

## 六、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∀e∈D, InstanceSplit(e)`：域里每条执行、每个方向，只要事件装配成一条消息（`HFH3Frames.scan` 给出 `Content`，即**不带 trailer** 的终态），就存在「若干中间响应段 → 一个首个字段段 → 其后的 DATA」这样的切分，中间不夹字段段。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

按本轮评审，这三项自此作为历史登记保留，下一阶段的首要目标直接对准 SD 2.0 冻结基线上的失步判定与五项核心性质。

## 七、本轮**没有**建立什么

- **切分不等于归属**：本轮说的是「哪些读取属于同一条消息」，不是「这条响应是为哪条请求生成的」。归属仍不在 `HFXH3Free.XRun` 里（F311、F312）。
- **一般的读方实例切分还没有建立（F337 部分解决）**，四项待办：F347（用 HS664 的读取位置 `j` 把字段段放回原读取位置，保留 DATA 的读取位置，按读取位置建立消息结构而把交付时间单独记，并区分未交付、部分消息与完整消息）、F348（补证切分唯一）、F349（覆盖带 trailer 的终态，并让中间响应各自有独立的实例身份）、F350（定义读方实例的存在条件）。
- 读方实例与写方实例相等只在这三条执行上验算，**不是一般定理**——一般地说，读方的交付序列与写方的事件序列之间只有 HS664 的字节来源与 HS667 的表对应这两条桥。
- **结论限定在无 trailer 的执行上（F349）**：主要定理的前提是 `HFH3Frames.scan d evs = Some (Content is_ h bs)`，而 HF 的 `HFH3Frames.accepted` 同时允许 `Content` 与带 trailer 的 `Ended`——带 trailer 的终态本轮没有给出对应的分解。中间响应段也只是作为字段内容列表留在 `is` 里，**没有各自独立的实例身份**。域里的三条执行都不带 trailer、也不带 1xx。
- 没有跨流或跨连接的实例合并（HTTP/3 里本就不允许），也没有中间件转发时的实例重切。
- 本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

## 八、下一轮

先把读方消息实例与实际执行接起来：HS669-A 做 F347 与 F348（按读取位置恢复消息结构、补证切分唯一），HS669-B 做 F349 与 F350（覆盖带 trailer 的终态与中间响应的实例身份，定义实例存在条件）。两步完成之后才是 HS669-C——接入 SD 2.0 的事务归属判定：以冻结基线上最终事实提取的五项核心性质为目标，不单独引用那条布尔判定、也不外填来源。要回答的是——纯 HTTP/3 的双端合规执行，能否仅凭现有协议语义推出 SD 2.0 的事务归属要求；如果不能，要区分协议自身缺少保证、HF 缺少表达能力、SD 缺少可提取事实这三种原因。本轮的实例切分正是提取「哪条消息」这一事实的前提。要分清三件事：**字段来源**（HS664：被交付的字段段来自哪一段字节）、**消息实例**（本轮：哪些读取构成同一条消息）、**事务来源**（这条响应是为哪条请求生成的）。前两件即使全部证明，也不自动给出第三件——这正是接下来要逐项判定的。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Inst HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2879 -->
