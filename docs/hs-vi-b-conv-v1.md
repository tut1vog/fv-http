# HS-VI-B HS638：条件性的正常 HTTP/1.1 响应对应

本轮（`theories/HSXConv.v`，新建）按 #902 评审第五节的优先级收敛 HS-VI-B 第一组：把归档条件从「配置的所有运行」改成「当前运行及其前缀」（HS-F281），把整组响应对应接到服务器自己已完成的记录上（HS-F282），合成一条不含 HCC-X 概念的正常 H1 响应对应总定理，并判定字段视图缺口的性质（HS-F279、HS-F280）。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、HS-F281：归档条件改写为沿运行的条件

HS637 的 `HSXIdx.FilesInOrder` 写在一个配置的**所有**运行上。评审指出这过强：配置允许中间响应，并不意味着它的每条正常执行都归档中间响应。

本轮把同样的两项条件写成一个状态上的谓词 `HSXConv.FiledAt`（每条归档记录对它所属的请求是终局的；首个等待位置以下没有空缺），再把它挂到运行本身：

- `HSXConv.FiledRun` 与 `SORead.STRun` 同构，只是每经过一个状态都要求 `FiledAt`。它说的正是**当前这条运行及其每个前缀**，不涉及配置的其它运行。
- `HSXConv.filed_strun`：`FiledRun` 蕴含 `STRun`，所以所有既有结论都能接上。
- `HSXConv.filed_of_order`：旧条件是特例——满足 `FilesInOrder` 的配置，它的每条运行都是 `FiledRun`，HS637 的结论一条不丢。
- `HSXConv.got_keys_filed`、`HSXConv.recs_indexed_filed`：归档键是 `seq 0 (c_owner k)`，`HSXPin.RecIndexed` 随之成立。证明与 HS637 相同，只是归纳时条件由运行自己提供。

**非空性检验**：`HSXConv.first_filed` 证明 HS630 的那条运行确实是 `FiledRun cl2 origin_idle l_first (ak4, as4)`——步骤见证就是 `HSXFirst.first_run` 用的那些，本轮补的是每个状态上的 `FiledAt`（`ak1`、`ak2`、`ak3` 的归档为空且首个等待位置为 0，`ak4` 的那条记录对 `gq` 是终局的且 0 号位置非空）。所以这个条件不是空条件。

## 二、HS-F282：接到服务器自己已完成的记录

评审指出 `HFMulti.vgroups_below` 就是现成的接口。本轮按它做完：

- `HSXConv.said_index`：数量界 `i < s_done s` 不必另加假设——`HFMulti.received_written` 从 `Steady ∧ Framings ∧ reads ∧ i < c_owner k` 给出 `HFMulti.Written`，在 `pre_final (s_pre s) = false` 时 `HFServerConn.vdone` 就是 `s_done`，于是 `i < s_done s`。
- `HSXConv.said_group`：`nth_error (vgroups s) i = nth_error (s_said s) i`，第一项条件 `length (s_said s) = s_done s` 由 `HFMulti.said_done` 从服务器运行给出。

`pre_final (s_pre s) = false` 是服务器一端的条件，说的是没有「已经写完但还没记入 `s_said`」的终局响应。它排除的就是 `vgroups` 的最后一组还停在 `s_pre` 里的那一刻。

## 三、不含 HCC-X 概念的总定理

`HSXConv.normal_match`：在 `FiledRun ∧ Framings ∧ reads ∧ pre_final (s_pre s) = false ∧ rlen (recs l) = cpos k` 下，客户端每条归档记录 `(i, a, e)` 同时给出

- 它消费的字节区间 `a = length (concat (firstn i us))`、`e = a + length u`，且 `c_all k = concat us ++ c_in k`；
- 它所属的请求 `nth_error (c_sent k) i = Some q`；
- 服务器**自己已完成**的那一组 `nth_error (s_said s) i = Some ws`；
- 这一组的文本来源 `Wrote (req_method q) (offers_upgrade q) ws u false h`；
- 以及 `Forall2 rsp_sim ws (got_of i (c_got k))`。

本轮在 `normal_match` 里顺手消掉了 HS636／HS637 还要手工给的四项前提：归档键在 `c_owner` 以下、`HSXPin.RecIndexed`、`length (recs l) = c_owner k`、响应组非空（由 `HSGot.steady_said_sim` 与 `FiledAt` 的无空缺项合得），以及字节等式 `cpos k + length (c_in k) = length (c_all k)`（由 `HFMulti.steady_minv` 在 `reads k` 下给出）和 `c_owner k <= length (c_sent k)`（按 `HFClientConn.c_owner` 的定义恒真）。

`HSXConv.first_normal` 把这条总定理落到 HS630 的运行上，不新造运行。

**完整的执行域（HS-F284）**。`normal_match` 的前提是五项，先列基础执行域：

| 基础执行域 | 含义 |
|---|---|
| `FiledRun c d l (k, s)` | 这是一条 `SORead.STRun` 执行（因而继承逐步数量限制 `s_done (snd b) <= length (c_sent (fst b))`），并且它经过的**每个**状态都满足 `FiledAt`：归档的都是终局响应，首个等待位置以下没有空缺 |
| `HFMulti.Framings k s` | 分帧义务，服务器日志与客户端已发请求两侧都查 |
| `reads k` | 客户端仍在读 |

在既定基础执行域之外仍需的两项条件，各只说一端：

| 条件 | 说的是哪一端 | 含义 |
|---|---|---|
| `rlen (recs l) = cpos k` | 客户端 | 客户端消费的字节全部被归档记录覆盖，没有读到一半的响应 |
| `pre_final (s_pre s) = false` | 服务器 | 没有写完但未记入 `s_said` 的终局响应 |

**结论的准确表述（HS-F285）**：这是**同序号响应组及读取语义的对应**，不是事务生成归属。定理陈述没有要求 `nth_error (s_log s) i = Some (Took q')`，而 `HFMulti.Framings` 本身仍然允许 `Refused`、`Idled` 之类的日志条目；「服务器为这个请求生成了这条响应」这种因果归属要由 SD-TR 的统一事务关系处理。

## 四、HS-F279：列表读取不是充分条件

HS637 的报告说「字段按列表读取」可以补上 `fs_sim` 到 `fsame` 的缺口。评审要求收紧，本轮的判定是：**不充分**。

`Spec.list_elems` 按逗号拆分并清理每个元素的首尾空白，元素**内部**的连续空格原样保留。`HSXConv.fs_sim_not_fkeep_list` 给出见证：`[(via, "a  b")]` 与 `[(via, "a b")]` 满足 `SpRun.fs_sim`，而 `via` 在 `HFField.std_lists` 里，`SNField.FKeep (B "via")` 仍然不成立。

正面能说的是 `HSXConv.fs_sim_elems`：对任意名字，`fs_sim` 保证值以及值的列表读取在 `SpRun.sq` 之后相等（用的是 `SpRun.list_elems_sq`）。也就是说两份字段记录的差别只可能是空白压缩，但 HCC-X 的比较要的是压缩之前的相等。

两项候选充分条件的判定：

| 候选充分条件 | 判定 |
|---|---|
| 该名字按列表读取 | **NO**（`HSXConv.fs_sim_not_fkeep_list`） |
| 两端的字段值已归一化 | **YES**（`HSXConv.fs_sim_norm`，见下节） |

普通字段与尾部字段同样适用：`Response.rsp_sim` 对两者都只给 `fs_sim`，`RField5.fsame` 对两者都要原值相等。

## 五、HS-F280：局部问题的结论与信息丢失点

评审要的局部问题是：正常 HF 执行里同一条响应实例的两端字段记录，是否满足 `fsame`。

**结论（HS-F283 的登记措辞）：已确认现有证明接口存在信息损失。该损失是否仅源于证明接口，或者反映形式化解析语义允许的实际差异，仍为 OPEN。目前没有获得合规执行反例。**

两点不能跳过：`RSer.rser_roundtrip` 给的是**一条**精确解析结果的存在性，推不出所有合法解析结果的精确一致；而且还要判断正常 HF 执行里的全部相关响应是否都落在 `RSer.rser_ok` 与 `RSer.rser` 覆盖的范围内。下面两段只说信息损失的位置，不是「缺口只在证明接口」的结论。

- `RSer.rser_roundtrip` 给出的是**精确**的结果：严格接收方把 `rser r` 读回来，得到的就是 `r` 本身，不是与 `r` 相似的某个响应。
- 而两端之所以只拿到 `rsp_sim`，是因为走了 `Response.resp_unique`，它经过 `Response.spec_resp_complete`，后者的结论本身就只到 `rsp_sim`（可执行参照把字段值做了 `sq` 归一化）。HS 这一侧拿到的 `rsp_sim` 正是从这里来的。

所以要回答这个局部问题，需要的是解析层的一条定理：同一个配置文件（profile）在规范序列化的字节（`RSer.rser_ok`）上解析是确定的，于是客户端读回来的就是服务器序列化的那一条。这属于 `Response`／`RSer` 这一层，不属于 HS，本轮没有去证。**目前没有发现合规执行的反例**，也就是说还没有迹象表明合规 HTTP 通信会因此出现真实语义分歧（评审表里的第二、第三层仍是 OPEN）。

本轮能给的桥接是归一化这一侧：

- `HSXConv.fs_sim_norm`：两端的字段值都已经被 `sq` 归一化时，`fs_sim` 直接给出字段列表相等。
- `HSXConv.fsame_same`、`HSXConv.fs_sim_fsame_norm`、`HSXConv.rsp_sim_fsame`：于是 `Response.rsp_sim` 加上两端的归一化条件，给出 HCC-X 要的 `RField5.fsame`（普通字段与尾部字段）。

`HSXConv.Squeezed` 是**已证的充分条件**：它没有被证明是必要条件，也没有被证明是 HTTP 标准自身的义务。归一化条件可以在每一端各自检查，不需要比较两端的记录，也不需要收紧协议执行域。按评审的裁决，本轮没有放宽 HCC-X 的字段比较，也没有收紧 HF 的合规执行域。

## 六、各线可以复用什么

| 结论 | 可复用于 |
|---|---|
| `HSXConv.normal_match`、`HSXIdx.recs_full` | 与 HCC-X 版本无关的协议执行成果，HCC-X v0.1、v0.2 与 SD-TR 都可以直接引用 |
| `HSXConv.said_group`、`HSXConv.said_index` | 任何需要把客户端视角的组号换成服务器 `s_said` 序号的地方 |
| `HSXConv.rsp_sim_fsame` | HCC-X 字段视图一致性，条件是两端字段值归一化 |
| `HSXConv.fs_sim_not_fkeep_list`、`HSXIdx.fs_sim_not_fsame` | SD-II 判断字段语义标准时的两个见证 |

## 七、本轮的四个固定问题

1. **新证明了 HTTP 协议本身的什么性质**：在正常 H1 流水线（按序归档、分帧成立、客户端仍在读、没有未记入的终局响应、消费字节全被记录覆盖）上，客户端每条归档记录与服务器自己已完成的那一组响应逐条对应，并带着确定的字节区间与文本来源。归档顺序本身是定理，不是假设。
2. **消除了 HCC-X 的哪一项实际安全义务**：没有消除任何一项——本轮的成果是协议侧的，HCC-X 的一般 Safe 定理仍然 OPEN；但它把「两端响应是不是同一条」这项义务从假设变成了条件性定理。
3. **是否改变了某个执行域上的 YES/NO/OPEN**：没有。本轮不产生新的投影执行。
4. **是否发现需要其他分支处理的问题**：是。`fs_sim` 与 `fsame` 的差（HS-F279、HS-F280）落在字段语义标准上，若 `Response`／`RSer` 层给不出解析确定性，就要由 SD-II 判断字段比较的标准是否需要修改。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

本轮不产生新的投影执行，判定一行未变。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSXConv.v`（新建）：`filed_strun`、`filed_of_order`、`got_keys_filed`、`recs_indexed_filed`、`said_index`、`said_group`、`fs_sim_not_fkeep_list`、`fsim_values`、`fs_sim_elems`、`filed_at_last`、`normal_match`、`first_filed`、`first_normal`、`fs_sim_norm`、`fsame_same`、`fs_sim_fsame_norm`、`rsp_sim_fsame`。

## 本轮没有做的

- HS633 的混合运行（`HSXMixed`）没有做 `FiledRun` 的非空性检验，只有 HS630 的那一条；`HSXIdx.mix_match` 仍然按 HS637 的路线直接计算 `RecIndexed`。
- `HSXPin.recs_match` 的文本列表 `us` 与 `HSXJoin.srv_texts_tile` 的文本列表之间的逐项相等仍未给出。
- 完整性标志（HCC-X 的 `HComplete`、观察里的 `None true true` 与 `XOne.FromHF`）的执行依据还没有统一提取。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2400 -->
