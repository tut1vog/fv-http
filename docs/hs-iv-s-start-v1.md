<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1245 -->

# HTTP 标准安全性 HS-IV-S（第二批）：读取位置就是组的起点

机证在 `theories/HSStart.v`（HS392–HS394，5 条）。没有新增执行域。

HS-F177 指出 `HSHeadTail.gotat_head_index` 缺的那个前提：**客户端是从响应自己的起点开始读的**。
在那之前这件事只被表达为「存在一段两侧都能解析的字节」，与客户端**实际消费的区间**没有绑定。
这一批把它绑上。

## 1. 绑定本来就在不变量里（HS392）

`HSIdle.AheadC` 的组内支说：客户端前方的字节是 `w ++ …`，
而 `w` 正是服务器为**它所拥有那个序号上尚未读过的那段组**写出的octets。
`HSAhead.minvc_aheadc` 又说这同一串字节就是客户端自己的输入再加上一截。

两件事合起来：**客户端在该序号上还没归档任何记录时，它的输入与它自己那一组的octets从同一处开始。**
这就是 `HSStart.read_starts_at_group`。两串在同一个延长上相等，必有一串是另一串的前缀；
究竟是哪一串，说的是客户端有没有把服务器写出的那段**收全**——这是本批**唯一**留着没定的事。

## 2. 头部收全时，该序号上的条款随之成立（HS393）

`HSRHead.wrote_single_head` 说：服务器为**只含一条响应**的组写出的octets就拼出那条响应的头部。
所以当客户端的输入以它们开头时，`HSHeadTail.sentas_of_start` 就能用在它在那里解析出来的东西上
（`HSStart.start_sentas`，纯字节层面，与运行无关）。

`HSStart.run_start_sentas` 把它包装成**绑定见证**的形式（HS-F183 整改）：
前提是这一组的**某一份**写出字节连同「客户端输入覆盖这一份」，
而不是原先那条「所有满足 `Wrote` 的编码都被覆盖」的全称前提。
后者比论证用到的强，也比任何运行能供给的强——运行手里只有它自己的服务器写出的那一份文本。

去掉全称量词同时暴露出一件事：原来的 `JRun` 与 `HSIdle.MInvC` 在这条定理里**什么也没做**，
它们只是造出一个见证，而那个见证随后还得由前提自己覆盖。
所以这两条前提从陈述里删掉了，而不是留着不用；
运行真正的贡献是 `read_starts_at_group`，它写在第 1 节，也写在 `start_obligations` 里。

## 3. 接上分离归纳（HS394、HS-F178）

记录一旦归档，`HSHeadTail.gotat_single_head` 就把它变成该序号上的 `HSTail.GotAt`
（`HSStart.run_start_gotat`），而那正是 `HSKeepBut.gotinvbut_file` 对这一步要的东西。

**序号不变的那一步对应的是中间响应**。按 `K_final`，
最终响应归档时等待队列少一条、发送记录不变，所以可达状态上拥有者序号**加一**。
`HSStart.run_start_gotat_advance` 给出推进那一步：序号加一之后，
`HSTail.GotAt` 的第三项不再空成立——它要求这一组被归档到底——
而只含一条响应的组由那一条记录正好满足。所以推进那一步并不比不推进那一步多要什么。

所以对「组只有一条响应、从它自己的起点读、方法不带正文」这一支，
分离归纳在该序号上的义务已经兑现，**归档与归档并推进两种步骤都有**。

## 4. 这一批没有给什么

`HSStart.start_obligations` 把剩下的那个二选一单独写出来。未给的是：

- **HS392 的第二支**：客户端只收到服务器写出的一部分。
  那时读点仍然是组的起点，而客户端可能已经读到完整头部（头部完全可以先于正文到齐），
  只是这一支里没有把那份记录与服务器决定的记录对上的证明；这一支没有闭合。
- **该序号上已有记录的情形**（`got_of` 非空）。HS392 需要它为空，
  因为那才使「尚未读过的那段」就是整组。对同一组里更靠后的响应，
  同样的论证要落在**那一段**而不是整组上（`HSRHead.GotAtPiece`）。
- **多于一条响应的组**。`HSRHead.wrote_single_head` 只管一条；
  更长的组里每条中间响应各有自己的octets，本批不拆它们。
- 与 `HFMulti.Framings` 无关：本批既不要它，也不给它。

## 5. 检查

- `scripts/check-hs.sh`：50 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
