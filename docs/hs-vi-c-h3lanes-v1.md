# HS-VI-C／HS678–HS679：同一条连接的两种来源登记，与盲答执行下的来源可达性

本轮一个文件：`theories/HSH3Lanes.v`。HS677（G10，`theories/HXMade3Put.v`）给了「整条响应一个来源、每条流一条响应」的构造器，本轮用它在 HS663 的两流连接上造出**两条来源登记不同、投影完全相同、都满足 `HXMade3.Grounded` 的执行**，并把 HS681 的盲答执行按三种来源模型逐一检查可达性。

**HTTP/3 判定登记**（用户 2026-12-30 复验后的登记表）

| 研究命题 | 当前结论 |
|---|---|
| `HSH3Fit.H3Fit` ⟹ `TRConn3.In_turn` | **NO**（HS681） |
| `HSH3Fit.H3Fit` 保证冻结 SD 2.0 无失步 | **NO**（HS681） |
| `HXMade3.Grounded` 足以唯一确定生成来源 | **NO**（`HSH3Lanes.mix_two_sources`） |
| 连接投影与客户端使用事实足以决定 SD 2.1 判定 | **NO**（`HSH3Lanes.mix_two_verdicts`） |
| HS672 的提前声明在 SD 2.1 下是否失步 | **YES**（`HSH3Lanes.message_plus`、`part_early_plus`） |
| `blind_c` 在带实际使用事实的 SD 2.1 下的裁决 | **OPEN** |
| 完整 RFC 合规保证 SD 2.1 无失步 | **OPEN** |

附带的两条：`HXMade3.Grounded` ∧ `HXMade3.Own_stream` 在 `HSH3Blind.blind_c` 上**不可达**（`HSH3Lanes.blind_no_own`、`blind_w_no_own`）；冻结 SD 2.0 的判定**不**取决于来源登记（两条执行同一投影，`HSH3Safe.mix_verdict` 判同一结果）。

**限定**：第四行证明的是模型中两种满足 `Grounded` 的来源登记都可达并给出不同判定，**没有**证明真实实现能产生这两种业务因果历史；第三行同理，`Grounded` 只保证登记的来源在生成之前已有读取依据，不保证服务器真实业务处理的因果关系。第五行的使用事实是一个明确的响应字节，不是完整的客户端使用历史。

## 一、一般工具：响应帧能从哪里开始，是一个有限检查

`HXMade3Put.grounded_lanes` 要求「每条流的来源在这条流的**每一个**响应帧写出之前都已被听到」。在一条具体连接上这是有限多个位置的检查，本轮把它做成可计算的判据：

| 定义／定理 | 内容 |
|---|---|
| `HSH3Lanes.frame_at`、`HSH3Lanes.stream_at` | 下标 `n` 处是不是「请求流上的报文帧写出」，以及那是哪条流 |
| `HSH3Lanes.frames_late` | 这样的写出都在下标 `k` 或之后 |
| `HSH3Lanes.frames_on` | 这样的写出都落在给定的流号表里 |
| `HSH3Lanes.writes_at` | `HXMade3Put.Writes c c1 i` 就是「下标 `length c1` 处是流 `i` 上的报文帧写出」 |
| `HSH3Lanes.writes_late`、`HSH3Lanes.writes_in` | 两个布尔判据各自推出的事实 |
| `HSH3Lanes.heard_at_writes` | 在 `firstn k c` 上听到过，就在**每一个**写出位置都听到过（`HXMade3.heard_of_stays` 单调） |
| `HSH3Lanes.frame_writes` | 运行里的一个响应帧就是投影上的一次写出，所以它的流号一定是请求流（`HXMade3.put_in_run` 的 `carries`） |

两个布尔判据在 `mix_c` 上 `vm_compute` 即得：`HSH3Lanes.mix_frames_late` 说服务器的报文帧写出都在下标 26 之后，`HSH3Lanes.mix_frames_on` 说它们只在流 0 与流 4 上；而 `HSH3Lanes.mix_heard_zero`、`HSH3Lanes.mix_heard_four` 说下标 26 之前服务器**两条请求都已读到过一帧**。

## 二、HS678：同一条连接，两种来源登记

两个来源函数：

- `HSH3Lanes.src_own i`：请求流上的响应登记在**它自己那条流**的请求名下；
- `HSH3Lanes.src_four i`：每条响应都登记在**流 4** 的请求名下。

两者都满足 `HXMade3.Named`（只登记合法的请求流号）。`HSH3Lanes.mix_two_sources` 给出：

| 结论 | 执行一（`src_own`） | 执行二（`src_four`） |
|---|---|---|
| 是 HS663 连接的一次运行 | ✓ | ✓ |
| 投影 | `HSH3Core.mix_c` | `HSH3Core.mix_c`（同一条） |
| `HXMade3.Grounded` | ✓ | ✓ |
| 每条流恰一条响应（分组条件） | ✓ | ✓ |
| 流 0 上那条响应的来源 | 流 0 的请求 | 流 4 的请求 |
| `HXMade3.Own_stream` | ✓ | **不成立** |

执行二的 `Own_stream` 不成立，是由实际存在的那个帧算出来的：`HSH3Made.mix_split` 给出流 0 上响应头部的写出位置，`HXMade3Put.writes_put` 把它变成运行里的 `Put_after`，`HSH3Lanes.source_exists` 取出它的来源，再和 `src_four 0 = Some 4` 对上。

**这一条正面回答了用户上一轮的话：`Grounded` 仍不足以确定响应来源。** 两条执行里服务器都在写响应之前读到过被登记的那条请求，所以 `Grounded` 两边都成立；区别只在登记本身，而登记在线路上不留痕迹。反过来，`HSH3Lanes.own_of_own` 说只要来源函数登记的就是所在流，整条执行就是 `Own_stream`——这是把「按流号归属」写成来源模型的那一条。

## 三、HS679／F378：三种来源模型的判定与可达性

「可达」指：存在一条 `HXMade3.MRun`，投影是该连接，且来源登记满足这一行的条件。

| 来源模型 | 在 `mix_c` 上可达 | 在 `blind_c` 上可达 | 冻结 SD 2.0 判定 | SD 2.1 判定 |
|---|---|---|---|---|
| 任意来源登记（只要 `HXMade3.Named`） | ✓（`HSH3Made.mix_other_request`，HS663） | ✓，任意标签都行（`HSH3Lanes.blind_any_source`） | 与登记无关：`mix_c` 无失步、`blind_c` 有失步 | 随登记而变，线路定不下来 |
| `HXMade3.Grounded` | ✓，而且**两种不同来源都可达**（`HSH3Lanes.mix_two_sources`） | ✓（`HSH3Lanes.blind_grounded`，把那条响应登记为无来源） | 同上，不变 | **判定随登记而变，已证**：`HSH3Lanes.mix_two_verdicts` 给出使用事实相同、一条无失步一条失步的两次运行 |
| `Grounded` ∧ `HXMade3.Own_stream` | ✓（执行一） | **不可达**（`HSH3Lanes.blind_no_own`） | 同上，不变 | 可达处由 `TRMade3.own_fine` 给 `~ Astray` 与 `In_turn`；`blind_c` 上这条路被堵死 |

两件事要分开记：

1. **冻结 SD 2.0 的判定与来源登记无关**。`HSH3Safe.mix_verdict`（`Core (Src3 mix_c)` 且无 `Desync3`）与 `HSH3Blind.blind_desync3` 都只看投影，所以上表第四列三行相同。SD 2.0 判 `blind_c` 失步，不是因为它读到了某个来源登记，而是因为它按流号与读取次序推断来源——这正是 SD 2.1 要替换的那一步。
2. **SD 2.1 的判定取决于登记，而登记不被线路决定**。这一条第五节已经证到了执行层：`mix_c` 上有两次 SD 2.1 运行，连接投影相同、客户端的使用事实也相同，一条无失步、一条失步。要得到确定的判定，模型必须额外要求来源登记满足某个条件，上表第三行就是一个够强的条件。

## 四、盲答执行下的来源：`Own_stream` 被排除

`HSH3Lanes.blind_no_own`：对任何一条投影为 `HSH3Blind.blind_c` 的 `MRun`，只要它满足 `Grounded`，就**不可能**满足 `Own_stream`。证明是直接的：`HSH3Lanes.blind_writes` 指出流 0 上那条 200 的写出位置，`HXMade3.own_heard` 要求此处 `Heard_of 0`，而 `HSH3Lanes.blind_unheard` 计算出该前缀上服务器在流 0 上**什么都没听到**。`HSH3Lanes.blind_answer_elsewhere` 把结论说得更细：在 `Grounded` 下，那条 200 的来源**必然是别的流**（或无来源），绝不会是流 0 自己。

把它抬到 SD 2.1 的层面：`HSH3Lanes.blind_w_no_own` 说对任何 `TRMade3.WRun`，只要 `conn` 是 `blind_c` 且 `Grounded`，`Own_stream` 就不成立。`TRMade3.own_fine` 本来给出「`Grounded` ∧ `Own_stream` ∧ `By_stream` ⟹ 无 `Astray` 且 `In_turn`」，而 `HSH3Blind.blind_not_in_turn` 说 `In_turn` 在这里不成立——两条路线对上了：SD 2.1 想在 `blind_c` 上用「按自己这条流归属」清掉失步，是做不到的，因为那样的登记在这条执行上根本不存在。`HSH3Lanes.mix_w_own_fine` 把 `own_fine` 在 `mix_c` 上具体化，留着给 SD 2.1 的实例化用。

**仍未证明的是 SD 2.1 在 `blind_c` 上的判定本身**，但缺的不是运行：`HSH3Lanes.blank_w` 已经给出投影为 `blind_c` 的 SD 2.1 运行（经 `TRMade3.mrun_w`，来源一律登记为无）。缺的是**带实际使用事实的执行及其正式判定**——那条运行里 `TRMade3.Takes` 为空，归属检查是空真的，不能据此说安全或不安全。所以上表最后一列在 `blind_c` 这一格仍是 OPEN，已证的只有「`Own_stream` 这条路不可用」。

## 五、SD 2.1 下的具体判定（HS-F379、HS-F380、HS-F381）

### 1. 消息边界的失步不经来源登记（F379）

上一版把 HS672 的提前声明归到「经 `TRDesync.D_attribution` 判定、在 SD 2.1 下取决于登记」，**这是错的**，本节改正：`HSH3Early.part_early_message` 走的是 `DM_short`，属于 `TRDesync.D_message`，而 SD 2.1 的 `TRMade3.desync_is` 把三类线路层失步原样留在 `TRMade3.Astray` 旁边。于是有一般迁移定理

> `HSH3Lanes.message_plus t s : WRun t s -> D_message (deeds3 (conn t)) -> Desync_plus t`

对任何 SD 2.1 运行都成立，与来源登记无关。把 HS672 的见证接上去：`HSH3Lanes.part_early_plus` 给出一条投影为 `HSH3Safe.part_early` 的 SD 2.1 运行并判定 `Desync_plus`。**核心的否定没有一起升级**：`Core` 一侧要分别核对 `TRMade3.plus_exact`、`TRMade3.sound_verdict` 的前提（`Full_frames`、`One_way`、`Done_then`），本轮不做。

### 2. 同一条连接、同一种使用，两种 SD 2.1 判定（F380）

`HSH3Lanes.mix_two_verdicts` 给出 `t₁`、`t₂`：

| 项目 | `t₁` | `t₂` |
|---|---|---|
| 是同一状态上的 SD 2.1 运行 | ✓ | ✓ |
| `TRMade3.conn` | `mix_c` | `mix_c`（同一条） |
| `HXMade3.Grounded (inner t)` | ✓ | ✓ |
| 客户端的使用事实 `TRMade3.Takes` | 取流 0 响应的第 0 个八位组、归于请求 0 | **逐条相同** |
| `TRMade3.Desync_plus` | **不成立** | **成立** |

两条运行的使用事实用一条双向蕴含逐元素对齐，所以判定的差别不可能来自「用法不同」，只能来自登记：`t₁` 把流 0 的响应登记在流 0 的请求名下（`HXMade3.Own_stream`，经 `TRMade3.own_fine` 得 `~ Astray`），`t₂` 登记在流 4 名下，于是客户端取用的那个八位组归属不正确（`TRMade3.Astray`）。两边都用 `TRMade3.sound_desync` 把 `Astray` 与 `Desync_plus` 对上（`mix_c` 满足 `Sound3` 与 `HFXH3End.Prompted`）。

所以「SD 2.1 在 `mix_c` 上的判定」不是一个由投影决定的问题——这正是上一版报告说得过强、本轮补证的那一条。

### 3. 提升接口（F381）

本轮不再自己造 `WRun`：`TRMade3.mrun_w` 已经把任何 `HXMade3.MRun` 提升成保留投影与来源登记的 SD 2.1 运行。`HSH3Lanes.blank_run`、`HSH3Lanes.blank_w` 把它包成「任何连接都有一条不登记任何来源的 SD 2.1 运行」。**没有使用事实的提升结果不用来宣布安全**：`mrun_w` 给出的运行里 `Takes` 为空，归属检查是空真的，所以第 2 项里的两条运行都显式补上了 `WTake`，并经 `W_take` 的前提与客户端的实际行为对上（该流确实听到过那条响应报文、该请求确实已经发出）。`HSH3Lanes.blind_w_no_own` 也只断言「这种登记不可达」，不断言安全。

## 六、按 SD 2.1 重看此前依赖流号与读取次序的裁决

用户在 SD 2.1 的验收裁决里要求（第六节第 3 项）重新评价此前依赖流号、读取次序推断来源的协议裁决。下面是 HS 这边的完整清单与逐条登记。登记只说「在 SD 2.1 下现在能不能下结论」，**不为此开新的证明阶段**，得不出的照实记 OPEN。两个版本的裁决独立登记：下表不改动任何一条 SD 2.0 的结论，SD 2.0 保持冻结。

### 甲、以 `TRConn3.In_turn` 为前提的域内判定（HTTP/3）

| 裁决 | 内容 | SD 2.1 下的状态 |
|---|---|---|
| `HSH3Safe.verdict_from_domain` | 形式化合规域 ＋ `HFXH3End.Prompted` ＋ `In_turn` ＋ `Done_then` ＋ `One_way` ⟹ `Core (Src3 c)` 且无 `Desync3` | **OPEN**。`In_turn` 是「按读取次序推断归属」那一步，2.1 不用它；要重证，前提须换成来源登记条件（`TRMade3.own_fine` 的 `HXMade3.Grounded` ∧ `HXMade3.Own_stream` ∧ `TRMade3.By_stream` 是一个够强的候选），而该条件在整个域内是否可达未证 |
| `HSH3Made.no_desync_from_domain` | 同上去掉 `Done_then`、`One_way`，只结论无 `Desync3` | **OPEN**，同一理由 |
| `HSH3Turn.settled_no_desync` | 把 `Prompted` 换成 HS675 的 `HSH3Turn.Settled` 之后的同一命题 | **OPEN**，同一理由；本轮不改它，也不把 `In_turn` 加回合规义务 |

本轮新增的两条正是这三条的边界：`HSH3Lanes.mix_two_sources` 说 `Grounded` 这一层还不够（同一投影两种来源），`HSH3Lanes.blind_no_own` 说更强的那一层在盲答执行上不可达。

### 乙、具体执行上的判定（经冻结提取 `TRExact3.Src3`／`TRDesyncThree.Desync3`，归属由流号与读取次序推断）

| 裁决 | SD 2.0（冻结，不变） | SD 2.1 下的状态 |
|---|---|---|
| `HSH3Safe.mix_verdict`（HS663 两流连接） | `Core (Src3 mix_c)`，无失步 | **判定随来源登记而变，已证**：`HSH3Lanes.mix_two_verdicts` 给出同一使用事实下一条无失步、一条失步的两次运行，所以这条裁决在 SD 2.1 下不由投影决定 |
| `HSH3Blind.blind_verdict`、`HSH3Blind.blind_desync3`（盲答） | 有归属失步 | **OPEN**；已证的是「`Grounded` ∧ `Own_stream` 这条清白路线不可达」（`HSH3Lanes.blind_w_no_own`），没有建出投影为 `blind_c` 的 `TRMade3.WRun` |
| `HSH3Safe.fit_verdict`、`HSH3Safe.part_verdict`、`HSH3Safe.cut_verdict` | 各自无失步 | **OPEN**，未登记来源，也未建对应的 `WRun` |
| `HSH3Core.fit_core_iff`、`part_core_iff`、`mix_core_iff`、`cut_core_iff` | 核心与失步在这些执行上等价 | **OPEN**；SD 2.1 一侧的对应命题是 `TRMade3.sound_verdict`、`TRMade3.plus_exact`，要逐条实例化 |
| `HSH3Early.part_early_verdict`、`part_early_desync3`、`HSH3Early.declare_short_desync`（提前响应与短声明） | 有失步、不满足核心 | **失步一侧已迁移**（第五节 1）：走 `TRDesync.D_message`，与来源登记无关，`HSH3Lanes.part_early_plus` 给出 SD 2.1 运行并判 `Desync_plus`。**`Core` 的否定仍 OPEN**，要另核 `TRMade3.plus_exact`、`TRMade3.sound_verdict` 的前提 |

### 丙、冻结提取内部的来源推断规则

| 裁决 | 状态 |
|---|---|
| `HSH3Why.answers_request_first`（`TRConn3.Conn3` 的 `Answers` 必有一个已被问过的流起点） | 只适用于 SD 2.0。2.1 不经 `TRConn3.Asked_by` 定归属，这条**不继承** |
| `HSH3Why.stray_from_any_unread`（起点处没读过就记为 `Stray`） | 同上，只适用于 SD 2.0 |
| `HSH3Why.asked_by_needs_one_unit`、`HSH3Why.asked_by_without_done`、`HSH3Turn.in_turn_promptly`、`HSH3Turn.unasked_undelivered` | 都是关于 `Asked_by`／`In_turn` 自身的事实，SD 2.1 下不适用也不矛盾；保留为 SD 2.0 的接口 |

### 丁、HTTP/1.1 与 HTTP/2 这边

按用户的版本管理裁决，已有 HS 裁决**不自动继承**到 SD 2.1，所以下面几条一律登记为「SD 2.0 裁决，SD 2.1 下 OPEN」：`HSDOne.one_core`、`run_core`、`rfc_core`、`both_core`、`keep_core`、`should_core`（HTTP/1.1 各执行域的核心与失步等价）、`HSDTwo.h2_core`（HTTP/2，归属按流号）、`HSDIdle.idle_verdict`、`HSDIdle.stray_desync1`（空闲 408）、`HSBlind.head_known_core`（头部已知时的核心）。其中 `HSDTwo.h2_core` 与本轮关系最近：HTTP/2 的归属也只按流号，所以同一个「来源登记不被线路决定」的问题在那里同样存在，HTTP/2 一侧的 SD 2.1 兼容条件由 SD 线登记，用户已把它列为 SD21-F06。

### 清单之外

HS 这边没有别的裁决依赖流号或读取次序推断来源：其余结果要么是域内义务（`HSH3Fit.H3Fit`、`HFXBudget.H3Budgeted` 一类），要么是执行可达性与状态读出，都不经归属判断。

## 七、本轮没有做什么

- 没有给 `blind_c` 建带实际使用事实的 SD 2.1 执行，所以它在 SD 2.1 下的裁决仍是 OPEN（投影为 `blind_c` 的运行本身由 `HSH3Lanes.blank_w` 给出，`mix_c` 的两条带使用事实的运行见第五节）。
- 没有证明真实实现能产生 `mix_two_verdicts` 那两种业务因果历史：证到的是模型中两种满足 `HXMade3.Grounded` 的登记都可达。
- 没有建立完整客户端使用历史的忠实性定理：两条执行各自追加的是一个明确的响应字节。
- 没有把任何来源条件写进合规义务，也没有宣称 `Grounded` ∧ `Own_stream` 是最弱的充分条件。
- 没有改冻结定义，没有改 SD 线与 HF 线的文件，HTTP/3 的正式判定表不变。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3576 -->
