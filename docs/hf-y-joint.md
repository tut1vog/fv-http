# HF-Y 联合验收报告

开工基线 `a7e180907a1039f09eb8198729e8e82bb03a570f`，接续 [#1042](https://github.com/tut1vog/fv-http/pull/1042) 的 `e60a34aea365ee93bac5b618c43a07b887d44888`。复查 main 至 `c629cc412921065735d8bf284219b76ad9b1c97b`。#1014、#1016、#1017 见[前次记录](hf-y-entry.md)，#1021 的代理正文计数结果属于 IV-XV，本文的实现桥仍使用 IV949 和 DELTA46。复查 #1027 的分块转发证明，IV949 桥不依赖其新模拟。#1015、#1020 合入后直接引用 HSD。未导入开放场景分支。以本次累计 PR 的 head 和该提交的检查记录为准。

## 交叉评审

1. 两次相同 103 可以分别交付。H1 多次提交可以区分相同内容的区间。H3 获知终点后即使插入指令已读完，仍可能缺少字段交付。H2 同一复位线路也可能对应两种上交历史。
2. 首次生成的位置和策略值、完成请求的原始和解码序列、任意空闲标记前的实际输入、声明所需的当时依据、特定重发的事务与新尝试编号，都能由相应执行恢复。
3. HS/HSD 的 408 原准入在错误字段条件下被排除。SD 双流的冻结安全结果不变，两端 QPACK 日志都能核验也不能代替来源判断。IV 保持已消费区间。DELTA 重放到共同状态的第一处分叉。下游仍承担的条件见[累计表](hf-y.md)与各阶段报告。

## I · 生成

在 [H1/H2 同步回调](hf-y-handoff.md) 和 [H3 帧位置](hf-y-i.md) 上补 H2 分组。`HYGroups.issued_at` 用实际 WSay 之前尚无第 k 组、之后该组已有首单元来索引决定。在任何两个这样的切点，`unique` 给出时刻和决定相等。`extends` 用 HFXH2Msg.uscan_more、parts_more 保存首单元。`retained` 另要求延伸仍是合法 WRun。分组取流内序号，输出帧范围用 u_from、u_to，接收侧从 kept_units 得到。在静态 HPACK 和字面值的 GET 上，事件 4、8、12 分别生成两个 103 和 200，组 2 含帧 2 至 5，实际正文 hi，尾部 etag。该策略把 hi 作为一步决定，写成两帧。标签 Reject 表示不应用资源，103 不终结流。生成规则覆盖单帧初始 HEADERS，分片的来源继续用 HFXH2Msg.block_source，未将最后一次 CONTINUATION 当作首次决定。

主线合入 #1022 后，`HYUse.at_decision` 对任意直连 run 证明 SD 2.1-A 的 TRMade3.Right 恰好对应第 k 次实际生成、当时策略指定的请求及此前客户端已经开始该请求的证据。它没有要求服务器已读。`HYUse.use_contrast` 在 HYStream3 的两条执行上追加同一个 WTake，把流 0 偏移 8 的 DATA 帧字节用于请求 0。冻结观察相同。来源 0 时无 Astray，来源 4 时有 Astray。仍取来源 4，去掉使用事件后无 Astray。此处由 TRMade3Ex.goes_run、fine_ok 和 astray_at 核验，判定变化依赖实际使用，单独的错源不足以推出失步。

## II · H1 有限前缀与投影

`HYArchive.recover` 对每条 HFYConsume.path 归纳，恢复按提交次序排列的完整报文、当前未完成部分以及四个队列。每个报文的连接和序号取自 Assign。对任意列表切开，`boundary` 从先前报文的长度恢复原始边界，同时由 ReqOctets 给出实际解码正文。前缀没有 Commit 时只记录已归入的内容，不填入一个未来请求。

`HYSequence.rebuild_all` 量化有限组列。前提是请求都已提交、队列为空、每个响应采用 [HYChunk](hf-y-response.md) 的 100 加分块最终响应、写方结束且读方接受。投影只取兼容 G4 in_order 的组，并单独检查重建后的 XRun。它将实际消费重建为 XsTake，用各侧累计字节给出偏移，保留实际 Accept 给出的归属。由旧步骤推出 ORun 和 G9 原子嵌入、逐实例 Made_for、Credited 及双向字节，未假定读者正确。新执行没有从一开始持有完成正文。回顾重建可以合并写步，不保留回调与预读的内部时序。`HYComplete.recut` 另保留原写步和实际两个读取。正常见证为 xy 的 POST 和带尾部的分块 200。

`HYSequence.observed` 在宽域先证明来源追加保持和读写字节相等。`old_scope` 只给出进入按序投影的生成条件，`outside` 的 1 是错误标签，没有对应请求，不能作为来源证据。两个真实请求之间的错源见 HYJoint.equal_content。截断保留写出前缀和中止，由 HYChunk.alternatives 排除完整读取。完整执行的存在与所有同观察完成路径的边界由 HYBoundary.fixed、same_input 和 HYChunk.irrevocable 给出；local_only 保留 G4 当前后续与 Firm_pledge 的严格分离。

## III · 声明与交付

`HYRelease.evidence` 从 CDone 左侧的本地事件检查 CEnd 与解码后的有效消息。静态分支使用 HYBasis3.checked，动态分支限定一个 POST 响应及流 3 上的单条插入指令。它从 XRead 取得类型和指令字节，通过 HFXH3Units.Units 核验，在 Instruction 之前检查读入。容量 64、允许阻塞一流、已设置容量是初始会话配置。该子域不为任意动态会话证明编码器调度合规。

|历史|最早证据|声明判断|
|---|---|---|
|正常|读完 11 字节、解码后记录 CEnd|可 Check，声明与整段交付可达|
|阻塞后成功|stopped 已读 5 字节并有 CEnd；input_log 读完指令；ready 更新表；decoded 才 Deliver|前三处均不足，最后可核验、声明、交付空正文|
|阻塞后取消|Abandon 发出取消反馈|completed 失败，无完整交付依据|
|提前且同端点|CDone 时 11，之后 CEnd 仍为 11|当时不足|
|提前且异端点|CDone 时 8，后读到 11|当时不足|

`fixed` 对任意追加保留切点。`safe` 从检查结果导出 Drained 与 Prompted。宽 CRun 不受此策略约束。RFC 9114 §4.1 的消息检查和 RFC 9204 §2.2 的字段阻塞分别处理。HYReceive3.partial 的部分回调不提供整段交付。HS 的独立应用取 408 分支，未把同端点当作 SD 结论。

## IV · 连接、处理与协商

`HYSignals` 以一次尝试为索引，把日志动作依次投影到 H2 的 drive/WRun 和 H3 的 XRun。请求流、复位与 GOAWAY 使用同一流号；H3 的复位原因和接收通知由传输回调提供，旧 XReset 不含码值。H2 的 RST_STREAM 实际携带码值。a2 的跨连接重试选 H3，a3 的重试也用 H3。固定日志以 Buffered 摄入对应请求头，Passed 记录上交，Acted 记录行动。合法拒绝后不得继续工作是该子域的明确约束。处理过仍可取消，不能再诚实发出保证未处理的拒绝。仅发出 GOAWAY 不给客户端保证。双版本等号、发送和读取单调性见[生命周期](hf-y-lifecycle.md)。

`HYResume` 将级别标到请求流的具体 XSay。拒绝的握手结果为外部输入。旧连接取 late_t 前 11 步，客户端用记忆值写出，服务端未读该流。新连接从空状态以默认值运行 good_t，实际采纳设置后在位置 13 用 1-RTT 重发相同字段块。服务器读取 5 字节。renew 保持事务并递增尝试和连接号。该例核对 QPACK 预算，原 HFXBudgetEx 的测试字段块不提供完整 HTTP 请求格式证据。默认值若替代记忆值在完整 late_t 上会失败。前缀不要求对端最终出现，终局有声明、采纳和 Final 等条件才恢复 H3Budgeted。

## V · 逐角色的接入边界

依照[清单](hf-role-entry.md)和[处理顺序](hf-role-composition.md)检查。下表每项限于该行的角色、阶段、版本与等级。未接入项不由构造子自动放行，结论只称相应检查子域成立。固定配置从连接开始有效，显式租期按左闭右开事件区间检查。

|执行和入口|同一执行导出|环境与不适用项|尚未接入的完整入口|
|---|---|---|---|
|H1 双端 Must|HYRoles.endpoints1 由原 G4 及独立 XRun 恢复 KRun、SRun、唯一来源与实际读取|cl2、origin2、固定路由；直连无中继|全角色路由、错误分帧恢复、连接池和所有关闭调度|
|H2 双端 Must|endpoints2 恢复已读 POST、生成、交付和两侧 HFH2DebtHistory.sender_complies，writes2 查 send|默认窗口，单流，固定 HPACK 限制；无推送|TLS、设置变化及全部异常状态转移|
|H3 双端 Must|endpoints3 从日志提取两端 HFH3Audit.receiver_log 与 completed_set，plays、exchange 和生成前应用交接|静态表、默认参数、服务策略，流 4 和 0 的应用授权分别在 [7,9)、[8,10) 有效；无扩展|完整建连和所有反馈错误处置|
|H1 代理 Should|proxy 恢复下游 CompliantXRun、上游严格字节和每个最终响应的请求头依据|固定两跳配置、转发与 Expect 契约|任意逐跳改写、缓存|
|H2 到 H1 网关 Must|gateway 恢复 PRun、上游选取与前端交付，two_links 检查两个相同响应分别出现在连接 0、1 的事件 16、24|固定转换器和登记源 7，许可至事件 25 前|完整跨版本转换、任意动态表和错误恢复|
|H1 空闲 408 Should|HY408Joint.timed 在同一生成位置查时间、队列、读前输入与字段，分支保留已用及仅收到|时钟、错误解释格式和 UA 配置见 [408 报告](hf-y-408.md)|其他业务字段、无关方法和未选角色|

`HYInterpret.interpretation` 直接检查 HSDInterp.Base、ServerIdled 与 ClientStrict。对任意等级和两端选择，修订后已使用的 408 与 TRNeed.stray_ 的 Admit 相同，亦与 HY408Joint.entry 在修订执行上等价。旧执行仍因 HY408Audit.old_fields 不满足新增字段条件。`zero_interpretation` 对三个零输入选择恢复相同的 AdmitZ。仅收到时，ZFirst、ZAny 都允许第 0 项，ZNone 排除，客户端尚未使用。以上等价限于指定执行。

`accepted_wrong` 给出真实网关错绑及直接 H3 错源，证明以上入口不蕴含安全。对代理和网关不复用直连凭证。`cannot_borrow`、`two_links` 和 `expired` 分别排除错键、错连接、过期与错误提供者。

`HYBlank.reading` 由严格发送序列与服务器 Reading 分解，利用 req_one_cut 和 passed_end 消去任意多条已取或拒绝读尽的请求。`all_idle` 因此排除所有联合 Idled 切点上的非空纯空行；本地可达性和三种等级仍见 HYIdle.blanks 和 HY408Run.local_blank。`HY408Joint.shutdown` 在第七步后加实际 XsShut、XcClose，恢复完成连接的客户端寿命条件。服务端没有收到 GET，故不虚构匹配的 Complete 事件。原七步的生成、字段和归属不变。时间、生成实例、解释和使用的对照见 timed、exclusive、late_fields 及 HY408Audit.changed。

`HYGzip` 用 HFCoreCompletion.members、expand、CRC32 和 ISIZE 验证一个非压缩 DEFLATE 存储块，明文 ab，gzip 成员 25 字节，HTTP 块大小 19（十六进制）。与原 xw_ext 不同，这里变换确实有效。两者仍由 strict 拒 501，p_tc 在任意后缀读回。只覆盖该存储块子语言，不要求实现通用解压。

## 验证与复现

Rocq 9.3.0。以下命令在仓库根目录执行，检查号和 head 记录在累计 PR，避免在提交中自指。下游检查使用开工基线的脚本，合入测试由 GitHub 针对实际主线重新执行。

```sh
dune build -j 5 theories implementations/nginx/model implementations/nginx/bridge \
  implementations/haproxy/model implementations/haproxy/bridge implementations/conformance \
  implementations/lifecycle implementations/delta implementations/models implementations/pair
for check in hf sd hs iv-xi delta-i; do bash scripts/check-$check.sh || exit 1; done
python3 scripts/check-sd2-xa.py
python3 scripts/check-axioms.py --since a7e180907a1039f09eb8198729e8e82bb03a570f
{
  for f in theories/HFY*.v theories/HY*.v; do
    m=$(basename "$f" .v)
    echo "From FvHttp Require $m."
    awk -v m="$m" '/^(Theorem|Lemma|Example|Corollary) / {print "Print Assumptions "m"."$2"."}' "$f"
  done
} >/tmp/CheckHFY.v
rocq c -R _build/default/theories FvHttp /tmp/CheckHFY.v
```

本地 HF 7376、SD 765、SD2-XA 47 个单元通过。前序 HS 3040、IV 1779、DELTA 780 见[分阶段检查](hf-y-entry.md)。累计复核理论及实现桥接声明，包含既有定理。HFY25、26 独立开放。不声称覆盖全部部署、推送、扩展 CONNECT、完整缓存系统或 REF 全量精化。
