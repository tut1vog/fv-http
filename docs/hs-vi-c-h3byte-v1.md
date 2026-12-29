# HS-VI-C／HS662：一个位置就是流上的一段字节区间

本轮的文件是 `theories/HSH3Byte.v`（25 条）。HS661 的报告里写着「同一条物理字节区间能否被读两次并登记成两个位置」没有判定，评审（HS-F335）指出不能停在那里，而且这件事大半已经被传输层规则决定了。本轮把它证出来。结论只针对形式化协议模型。

## 一、位置与区间

一端在某条流上的「位置」就是 `HFXH3Free.heard` 里的第几项，按读的先后排列。本轮给每个位置配一段区间：

```
span_start w sid t j = length (octets (firstn j (heard w sid t)))
span_stop  w sid t j = length (octets (firstn (S j) (heard w sid t)))
```

也就是「这条通道上，这一端读到第 j 项之前共读了多少字节」到「读完第 j 项之后共读了多少字节」。

## 二、区间里的字节就是那一项的字节

`HSH3Byte.place_bytes`：若 `nth_error (heard w sid t) j = Some (txt, u)`，则在**写方自己的字节记录**里，

```
firstn (length txt) (skipn (span_start w sid t j) (octets (said (opposite w) sid t))) = txt
```

`HSH3Byte.place_bytes_state` 把同一件事落在连接状态的 `x_txt` 上。

证明短，是因为 `HFXH3Free.carried` 已经把传输层说完了：它的 `ca_took` 说读方的偏移恰好等于它读到的字节总长，`ca_read` 说读方读到的字节是写方写出的字节的前缀，一字不差。剩下的只是列表引理：第 j 项在 `octets` 里占的正是 `[span_start, span_stop)`（`HSH3Byte.nth_slice`），而后面再接多少字节都不影响这一段（`HSH3Byte.slice_prefix`）。

## 三、区间非空（F335 的关键一步）

传输规则本身允许读零个字节：`XRead` 的副条件在 `txt = []` 时都成立。非空来自读方的合规：`HFXH3Plays.In_` 的每一条读取规则都要求 `HFQpackWire.read_unit … txt = Some (u, [])`，而 `HFXH3Units.unit_nonempty` 说没有单元能从空字节串解析出来。于是

- `HSH3Byte.heard_nonempty`：合规读取执行里，每一项记录的字节都非空；
- `HSH3Byte.span_nonempty`：`span_start < span_stop`。

## 四、两个位置不共享任何字节

- `HSH3Byte.spans_disjoint`：`j₁ < j₂ ⇒ span_stop j₁ ≤ span_start j₂`。这一条是纯粹的单调性：前缀越长，字节越多。
- `HSH3Byte.places_apart`：把非空与不相交合起来，`start j₁ < stop j₁ ≤ start j₂ < stop j₂`。
- `HSH3Byte.place_once`：流上的一个字节至多属于一个位置。

所以在连接的一条执行里，「同一条物理字节区间被读两次并登记成两个位置」不会发生：读取把偏移前推它读到的字节数，而它读到的字节从不为空。HS661 的 `HSH3Once.delivered_once` 排除同一位置交付两次，本轮排除两个位置落在同一段字节上。

## 五、在 HS660 的交换上

- `HSH3Byte.fit_client_spans`：客户端在请求流上的三个位置是 0–6、6–9、9–12（响应的 HEADERS 帧与两个 DATA 帧）。
- `HSH3Byte.fit_server_span`：服务器在同一条流上的唯一位置是 0–8（请求的 HEADERS 帧）。
- `HSH3Byte.fit_request_bytes`、`HSH3Byte.fit_response_bytes`：这两段区间里的字节，就是对端写出的 `qhead`、`rhead`。
- `HSH3Byte.fit_places_apart`：客户端那三个位置两两不共享字节。

## 六、本域的三项固定报告

本轮说话的对象仍是一端的读取执行，外加连接的运行 D = `{t | (∃s, XRun t s) ∧ (∃i, In_ p q m b w t i)}`。按 F315、F336，局部性质与整体判定分开：

**可以登记的局部性质**：

- `∀e∈D, DisjointPlaces(e)`：同一接收端同一流的位置覆盖互不重叠、非空的字节区间（`HSH3Byte.places_apart`、`HSH3Byte.place_once`）。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。字节区间不重叠不等于消息不重复，消息实例还没有定义。

## 七、本轮**没有**建立什么

- 没有说区间不同就是两条消息（F337）。不同区间对应的是不同的**读取单元实例**；它们是否属于同一条 HTTP 消息，由消息语法与实例切分决定。本轮在 HS660 的交换上算出的三段区间 0–6、6–9、9–12 正是一个例子：三个单元实例（HEADERS 与两个 DATA），一条 HTTP 响应。字节相同的两个位置也不等于同一条消息，两个合法的中间响应可以携带完全相同的字段。
- 没有碰字段层：位置携带什么字段、什么时候算一条消息，仍是下一步（消息实例与 SD-2.0 的接口）。
- 没有跨流、跨连接的结论：只在一端、一条流、一条执行内部。
- 没有说读方一定会把读到的字节解释成单元：`XRead` 的字节与 `In_` 的解析是两件事，本轮用的是后者给出的非空性。

## 八、下一轮

HS663 按评审定下的其余优先级：异质并发、反序完成的双向 `HFXBudget.H3Budgeted` 合规执行（P0）；带放弃与取消的非空见证，见证里一条流在字段段等待期间被放弃、另一条正常完成（P1）；实际解码器状态与阻塞解除的对应（F334，P1）；消息实例的切分及其生命周期（P1）。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Byte HSH3Dom HSH3Fit HSH3Inst HSH3Once HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2766 -->
