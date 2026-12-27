# HS-V-C：请求正文起点取自执行本身（HS491–HS493）

**文件**：`theories/HSQstart.v`（15 条）。**整改项**：HS-V-B 评审的 F214。

## 问题

HS490 的两侧请求视图都走 `HSOne.qvf`，它把正文起点交给一个外部函数 `g : request -> nat`，两侧用同一个 `g`。于是「同一个请求值给出同一个起点」是定义带来的。`RField5` 的 F177 说 `qs` 是**该组件自己分帧时**正文相对消息起点的位置，所以这个数必须从各自的执行里取出来，再证两侧相等。

## 这一轮的做法

**起点的定义取自字节**。`HeadStart p x n`：在 `p` 下解析 `x`，头部占前 `n` 个八位组（`exists rl fs x1, Head p x rl fs x1 /\ n + length x1 = length x`）。三条性质：同一段字节上唯一（`head_start_one`，用 `HFServerRead.head_one`）；`strict` 与 `lenient_req` 给出同一个数（`head_start_sl`，用 `HFServerRead.head_strict_lenient`），所以它不取决于是哪一侧的 profile 在分帧；后面接上更多字节不改变它（`head_start_more`，用 `HFOctets.head_cut`）。`req_head_start`：任何一次 `Spec.Req` 解析都给出这个数。

**HS491，发送侧**。`SentStart k i n`：客户端第 `i` 个请求的起点，读自它自己写出的八位组——`HSJoint.WriteSpan` 里的那段 `ui` 与 `HFOctets.ReqOctets strict ui q cl`，`n` 是 `HeadStart strict ui n`。`sent_start_exists`：运行上每个已登记的请求都有这个数（经 `HSJoint.conn_write_at`）。`sent_start_det`：它唯一——同一个 `i` 上 `u` 由 `HFMulti.texts_unique` 定死，`ui` 由 `HFOctets.req_one_cut` 定死，头部的切点再由 `head_start_one` 定死。

**HS492，接收侧**。`TookStart d s i n`：服务器第 `i` 次完整读取的起点，读自它自己收到的八位组——`HSJoint.ReadSpan` 里的 `s_all s = u ++ y` 与 `Req lenient_req y q' r c'`，`n` 是 `HeadStart lenient_req y n`。`took_start_exists` 与 `took_start_det`（后者用 `HSJoint.sequence_reading_det`：同一段日志前缀下 `y` 唯一）。

**HS493，两侧一致**。`start_agree`：联合运行上 `SentStart k i n` 与 `TookStart d s i n'` 蕴含 `n = n'`。证明不把任何一侧的数据交给另一侧：写方的数来自 `c_out k ++ c_left k`，读方的来自 `s_all s`。桥是两步——`HSJoint.conn_span_match` 给出两个区间重合（于是两段消息等长），`HFOctets.req_octets` 把读方的消息切出来，`HSSpec.app_split_len` 据等长把两次切分对齐，得到 `y = ui ++ r`；再由 `head_start_more` 把写方的头部搬到读方的字节上，`head_start_sl` 消掉 profile 的差别。

**接到候选上**。`start_views`：在运行给出的 `SpRun.req_sim` 上（`HFConn.conn_requests`），两侧各用自己的起点造出的请求视图仍满足 `RField5.qok`——而 `agree eq (qs …)` 这一项现在来自 `start_agree` 这条定理，不再来自同一个函数。

**固定函数这一档**。评审允许的另一条路也给了：`qstart q := length (ser q) - length (req_body q)`，即序列化器的头部长度。`gu_head_start` 与 `one_sent_start`：HS-V-B 的见证运行（`HSProjEx.one_done_k`）上，执行给出的起点就是 `qstart gq`。`pq_octets`、`pq_head_start`、`pq_start_interior`：带正文的请求（`POST` 加 `Content-Length: 3`）上，这个数既不是 `0` 也不是整条消息的长度，确实是消息内部的位置。**适用条件写清楚**：`qstart` 只在组件按 `H1Ser.ser` 分帧时等于执行给出的数；同一个请求值可以用别的字节分帧，那时它自己的起点就是 `SentStart` 从那些字节读出的数。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

请求正文起点这件事：客户端写出的八位组里头部占多少（`SentStart`）、服务器收到的八位组里头部占多少（`TookStart`），两者在任何联合运行上相等（`start_agree`），且各自唯一（`sent_start_det`、`took_start_det`）。此前这个数是外部参数。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RField5.qok` 的 `agree eq (qs a) (qs b)`：此前由两侧共用的 `g` 保证，现在由执行本身给出（`start_views`）。F214 的前三条整改要求（发送侧取自实际写出、接收侧取自实际解析、`Normal` 范围内证二者一致）全部给出；第四条（固定 `g` 的忠实性与适用条件）在见证运行上给出并写明条件。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变 YES/NO/OPEN，但缩小了 HS490 结论的参数化程度：`qs` 不再需要外部函数即可在两侧对齐。把 HS490 的陈述本身改成按序号取用执行给出的起点，属于 HS496–HS498 的重述工作，本轮未做，所以主定理现在仍是参数化形式。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

F215（连接结束标志，SD-II 的冻结解释已到位：写方是「发送方决定关闭且是其最后一条响应」，读方是读方自己的认识，一致是要证的结论）、F216（`Normal` 未要求 `c_left = []`、`s_pre = []`，标签来源未导出 `IgTagOk`）、F217（`FullRead` 的跨端前提）、F218–F219（三项特殊回归统一用执行证据）。另外本轮没有做的一步：把主定理从「`g` 参数化的请求视图」改写成「按序号取 `SentStart`／`TookStart` 的请求视图」。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1704 -->
