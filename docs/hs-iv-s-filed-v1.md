<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1256 -->

# HTTP 标准安全性 HS-IV-S（第三批）：一个特殊分支在运行层上闭合

机证在 `theories/HSFiled.v`（HS395–HS397，7 条）。没有新增执行域。

第二批留下 `HSHeadTail.gotat_head_index` 的两个前提没动：
客户端在那个序号上**有几条记录**，以及服务器停下之后条款还**站不站得住**。
两者都在这里解决，并且合起来把分离归纳的**一个分支在运行层上闭合了**：
组只含一条响应、从它自己的起点读、方法自身不带正文。

## 1. 记录数量（HS395）

`HSStart.read_starts_at_group` 要求那个序号上**一条记录也没有**，
而 `HSHeadTail.gotat_single_head` 要求**恰好一条**。
两者之间差的就是客户端自己那一步归档，而它正好放进一条：

- `HSFiled.filed_once`：归档前为空、归档一条，归档后恰好一条。
- `HSFiled.filed_elsewhere`：在别的序号上归档，这个序号的数量不动。

## 2. 服务器停下之后（HS396）

- `HSFiled.groups_keep_quiet`：不再写出任何东西的服务器把组原样留着，
  于是每条条款都还在（`HSKeepBut.GroupsKeep`）。
- `HSFiled.groups_keep_answer`：**HS-F166** 指出，停下的服务器仍然可以答复
  已经登记在 `s_pre` 里的记录。那会把虚的最后一组变成实的，
  所以组**不是**原封不动——最后一组会变长。只要客户端还没走过那个序号，
  它仍然是一个 `GroupsKeep`：前面的组一个都没动，而变长的那一组客户端还没做完。

## 3. 分支闭合（HS397）

`HSFiled.run_file_gotinv`：客户端拥有的序号上组只有一条响应、它在那里还没归档、
这一组的**某一份**写出字节已被客户端输入覆盖、方法自身不带正文、
而且该序号周围的前缀已经满足分离条款——那么它归档之后，
**完整的 `HFMulti.GotInv` 成立**，不要分帧条件、不要客户端等级、不要执行域。
（按 HS-F183，覆盖前提是绑定见证而不是全称量化所有编码；
去掉全称量词之后 `JRun` 与 `HSIdle.MInvC` 在这条定理里不起作用，已从陈述里删去。）

`HSFiled.run_file_strict` 再经 `HSIdle.gotinv_strict` 给出 `HSParse.StrictAttrib`。

## 4. 最终响应归档时序号推进（HS-F178）

上一版的三条定理都要求 `c_owner k' = c_owner k`。按 `HFClientConn.c_owner`
的定义（`length (c_sent) - length (c_wait)`）与 `K_final`
（等待队列少一条、发送记录不动），序号不变的那一步对应的是**中间响应**；
**最终响应**归档时序号加一。400 与 408 都是最终响应。
所以原来宣称闭合的那个分支，其定理前提与目标里真实的 `K_final` 步骤对不上。

本轮补齐：

- `HSFiled.owner_advance`：序号推进的那条算术，唯一前提是
  `HFClientConn.KInv` 本来就带着的队列不变量（发送记录以等待队列结尾）。
- `HSFiled.final_filing_reachable`：一条**实际可达**的非空实例。
  `HSIdle` 的交错运行里客户端在序号 0 上归档走私响应并走到序号 1
  （`lax_crossing_run`），HEAD 失步运行里它先在 0 再在 1 上归档
  （`head_desync_run`）；两条都是整条运行，不是手工拼出来的状态。
- `HSFiled.run_file_advance_gotinv`、`run_file_advance_strict`：推进那一步的条款，
  前缀由 `HSKeepBut.gotinvbut_file_advance` 带着，
  序号上的那一条由 `HSStart.run_start_gotat_advance` 给出。
  序号加一之后 `HSTail.GotAt` 的第三项不再空成立——它要求这一组被归档到底——
  而只含一条响应的组由那一条记录正好满足。
- `HSFiled.run_file_strict_head` 现在同时覆盖两种步骤：对 HEAD，方法那一侧的条件是
  **白给**的——HEAD 无论什么状态码都不带正文，而使任何方法变成隧道的那一个状态码是 101
  （`HSHeadTail.head_no_body`、`head_not_tunnel`）。

## 5. 这个分支之外还有什么

- 多于一条响应的组；
- 该序号上已经有记录的情形；
- 客户端只收到服务器写出的一部分（以上三条来自第二批）；
- 以及前缀条款 `HSTail.GotInvBut` 本身——`theories/HSKeepBut.v` 只负责**带着它走**，不负责**造出它**。
- 覆盖前提本身：`HSStart.start_obligations` 只给出二选一，
  「客户端已收全这一份写出字节」仍然是个前提，不是运行的推论。

## 6. 检查

- `scripts/check-hs.sh`：51 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
