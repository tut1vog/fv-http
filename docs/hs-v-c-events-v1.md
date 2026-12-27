# HS-V-C：三条特殊运行的区间改由运行自身给出（HS-F219）

**文件**：`theories/HSEvent.v`（21 条）。**任务**：HS-V-B 评审的 F219——连接级的特殊回归必须和正常响应组一样使用独立投影，记录区间要由运行自己的步骤给出，不能手工填写；评审特别点名 HS274 的实际消费区间与客户端连接结束标志。

## 区间从哪里来

HF 的联合运行本身不带事件表，但 SD-II-O 的两个标注运行就是为此准备的：

| 关系 | 出处 | 每步的标签 | 对步骤的额外要求 |
| --- | --- | --- | --- |
| `SORead.STRun` | `theories/SORead.v` | `SORead.jlab`：客户端归档一条响应时，取它在该步前后的消费位置 `SORead.cpos` | 每步要求 `s_done <= length (c_sent)` |
| `SOFour.JTr` | `theories/SOFour.v` | 同上 | 无，`SOFour.jtr_jrun` 把它还原成 `HFConn.JRun` |

`cpos k = length (c_all k) - length (c_in k)`，就是客户端自己已经消费掉的字节数，`HSProjRead.ic_ev` 把这些标签整理成 HCC 需要的 `ic` 表。所以区间的两端来自客户端在自己那一步前后的状态，**没有任何一端是写进去的**。

HS274 的运行必须用 `JTr` 而不能用 `STRun`：那条运行里服务器在客户端还没发出任何请求时就写出了 408，`s_done = 1 > 0 = length (c_sent)`，`STRun` 的条件在那一步就不成立。这一点本身也值得记下来——**要求「服务器的回答数不超过客户端的请求数」会把连接级 408 这一类运行直接排除在外**。

## 三条运行

| 运行 | 重建为 | 标签表 | `ic_ev` | 判定 |
| --- | --- | --- | --- | --- |
| 空闲 408（普通 GET，HS478） | `idle_strun`：`STRun cl2 origin_idle l_opts (ik4, is3 m)` | `l_opts` | `[(0, (0, length t408))]`（`opts_ic_ev`） | `Safe`（`idle_safe_ev`） |
| `OPTIONS *` 的 408（HS480／HS500） | `opts_strun`：`STRun cl2 origin_idle l_opts (ok4, os3 m)` | `l_opts` | 同上 | `Gap`（`opts_gap_ev`） |
| HS274 的交叉运行 | `cross_trace`：`JTr cl_lax origin_late l_cross t (km5, sm4 m)` | `l_cross` | `[(0, (length head408, length (c_all km5)))]`（`cross_ic_ev`） | `Viol`（`cross_viol_ev`、`cross_viol_faithful`） |

前两条运行形状相同，只有请求不同，所以标签表也相同（`l_opts`：六个 `JNone`，最后一个 `JRec 0 0 (length t408)`）。`l_cross` 是八个 `JNone` 加 `JRec 0 (length head408) (length head408 + length smug_t)`。

两端的具体数字也单独记下来，便于核对：`opts_cpos` 给出客户端归档那一步前后的位置是 `0` 与 `length t408`，`cross_cpos` 给出 `length head408` 与 `length (c_all km5)`——客户端先丢掉了 408 的头部，所以它那条记录从 `length head408` 起算，而这正是 HS274 的要害。

`cross_recs_lax` 证明 `SOResp` 手写的 `l_lax` 就是这条运行产生的记录表，于是 SD-II-O 在那份记录表上的两条结论可以原样搬到运行自己的记录上：`cross_inst_v_ev`（按 `vgroups` 的候选成立）与 `cross_not_r_ev`（按响应的候选不成立，`SOResp.lax_not_r`）。

## 客户端的连接结束标志

评审点名的第二项。`cross_end_from_read` 把客户端那一步的读取结论写出来：客户端把那段字节读成 `CRead smug_r [] CKeep`，也就是**它自己认为连接继续**，于是 `HSEnd.got_rclose km5 0 true = false`；服务器那边 `HSEnd.said_rclose (sm4 m) 0 true = true`（它写出 408 时用的是 `CClose`，而且那是它最后一条响应）。两个值都取自各自的状态，没有一个是从对方推出来的。

`HSSafe6.cross_viol` 原来把**读方**的响应视图也按 `rend = true` 构造，这在这条运行上不是读方自己的值（#799 已经登记过这一点）。本轮把它按那个标志一般化（`cross_viol_gen`，读方的结束标志对 `RResp5.EndWF` 没有义务，所以违反与它无关），再用两端各自的值重新给出一次违反（`cross_viol_faithful`）。空闲 408 那条运行上两端的值相同（都是 `true`，`HSEnd.idle_end_agree`），`idle_safe_ev` 直接用各自的值陈述。

至此三条特殊运行的投影里，写方视图来自客户端自己的请求表（`HSProjReq.iw_of`）、读方视图来自服务器自己的日志（`HSProjReq.ir_of`，这里都是空的——服务器一条请求也没读）、组的区间是服务器自己写出的那段（`cross_ig_from_spans` 把它和正常组用的 `H1Joint.spans_of` 对上，只是不带标签，因为连接级 408 不回答任何请求序号）、记录区间来自运行自身的标签，两端的结束标志来自各自的状态。**没有一项是手工填写的。**

## 判定的变化

| 命题 | 原判定 | 新判定 | 依据 |
| --- | --- | --- | --- |
| `forall e in ExecBase, ~ Viol(pi(e))` | OPEN（已有否定候选，等 F219） | **NO** | `exec_base_noviol_no_ev`、`cross_viol_faithful`：`ExecBase` 里存在一条运行，它的**忠实**投影被 HCC v1 判为 `Viol` |

其余各项不变：

| 域 | `forall e, Safe(pi(e))` | `forall e, ~ Viol(pi(e))` | `exists e, Gap(pi(e))` |
| --- | --- | --- | --- |
| `ExecBase` | **NO**（`HSDomains.exec_base_safe_no`、`exec_base_no_safe_universal`） | **NO**（本轮，`exec_base_noviol_no_ev`） | **YES**（`HSGap.opts_gap_run`、`opts_gap_ev`） |
| `ExecRfc` | **NO**（`HSDomains.exec_rfc_safe_no`） | OPEN | **YES**（`HSDomains.opts_rfc` ＋ `opts_gap_ev`） |
| SHOULD 域 | OPEN | OPEN | OPEN |
| 策略域 | OPEN | OPEN | OPEN |

**这条改判必须和它的前提一起读。** 那条运行里客户端不遵守 SHOULD（`HSDomains.cross_not_should`，即 `HSIdle.lax_adrift`）：它在只读到 408 的一部分后把余下的字节当作下一条响应的开头，继续在同一连接上发请求。所以这条 NO 说的是「HF 的基础执行域**不**排除 HCC v1 意义下的通信历史违反」，**不是**「HTTP/1.1 的推荐行为允许请求走私」。HTTP/1.1 请求方向 SD 1.0 的安全结论（HS-IV 的冻结域，要求客户端遵守 SHOULD 且不漂移）仍是 YES，不受影响。

`ExecRfc` 的那一项仍然 OPEN，原因不变：`ExecRfc` 只约束服务器步骤，要把 HS274 的运行登记进去得把它重建成带 `HFLimits.RefusalStep` 的路径，本轮没有做。它现在是最靠近的一个待办。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

三条特殊运行各自的标注重建：`idle_strun`、`opts_strun`（`SORead.STRun`）与 `cross_trace`（`SOFour.JTr`），以及它们的记录区间（`opts_ic_ev`、`cross_ic_ev`）与端点位置（`opts_cpos`、`cross_cpos`）。还有客户端在 HS274 那一步的读取结论（`cross_end_from_read`：`CKeep`），和服务器组区间与正常组提取函数的对应（`cross_ig_from_spans`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「连接级回归的记录区间由人工填写」这一项（F219）。三条运行的 `ic` 现在都等于 `HSProjRead.ic_ev` 作用在运行自身标签上的结果；连带也消除了「读方的连接结束标志按写方的值填写」这一项（`cross_viol_gen` ＋ `cross_viol_faithful`）。HS274 在按响应的候选上仍然为否（`cross_not_r_ev`），这条结论现在成立于运行自己的记录表。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

改变一项：`forall e in ExecBase, ~ Viol(pi(e))` 从 OPEN 改为 **NO**。这是本轮唯一的改判，依据是 `exec_base_noviol_no_ev` 与 `cross_viol_faithful`——违反见证的投影已经没有手工成分。`ExecBase → Safe` 仍为 NO，`ExecRfc` 的 `~ Viol` 仍为 OPEN，SD 1.0 的 YES 不变。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `ExecRfc → ~ Viol`：把 HS274 的运行重建成带 `RefusalStep` 的路径，判断那条违反是否也落在 RFC 义务域内。这是现在最重要的一项——它决定「遵守 RFC 的拒绝义务」是否足以排除违反。
2. SHOULD 域的三项：那条违反的客户端恰好不遵守 SHOULD，所以 SHOULD 域上是否仍有违反，要么给出新见证，要么证明没有。这正是 HS520 要回答的「需要哪些附加条件」。
3. 任意有限正常请求前缀之后的连接级 408（HS506–HS520）：目前三条运行的请求数都只有 0 或 1 条，一般的 n 条前缀还没有。
4. F217 余下的一半：从 HF 客户端步骤关系导出 `HSFull.SimRead`，而不是把它当前提。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1772 -->
