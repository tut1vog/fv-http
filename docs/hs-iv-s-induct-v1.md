<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1273 -->

# HTTP 标准安全性 HS-IV-S（第五批）：分离归纳合成，以及它还要什么

机证在 `theories/HSInduct.v`（HS401–HS402，11 条）。没有新增执行域。

这一轮的零件是：分离条款的保持性（`theories/HSKeepBut.v`）、
客户端读点的读法（`theories/HSStart.v`）、一个分支在运行层的闭合（`theories/HSFiled.v`）、
以及判定三类情形的那个谓词（`theories/HSCases.v`）。
这一批把它们装进**一个归纳**，并说清楚这个归纳**还差什么**。

**这不是对 `HSFixed.DomShould` 或 `HSFixed.DomKeep` 的判定。**
它是那两个判定所需证明的**形状**，其中已经兑现的义务都已兑现，剩下的都已点名。

## 1. 归纳本身（HS401）

`HSInduct.ButRun` 是一条每一步都保住分离条款的运行：

- 服务器步要 `HSKeepBut.GroupsKeep`；
- 客户端步在它归档的那个序号是**豁免序号**时什么都不要，否则要那里的条款；
- **不要** `HFMulti.Framings`、不要任何级别、不要任何执行域。

配套：`HSInduct.gotinvbut_fresh`（起点处条款空成立）、`gotinvbut_same`（记录与拥有者都不动时转移）、
`butrun_jrun`、`butrun_gotinvbut`、`butrun_gotinv`、`butrun_strict`。

`HSInduct.butrun_strict_quiet`：豁免序号上什么都没归档、客户端也没走过它时，
那里的条款是**空的**，归纳**独自**就给出严格归属。

## 2. `DomKeep400` 上的分类少了一类（HS402）

`HSTimeout.keep400_cases` 把 `HSAlign.DomKeep400` 覆盖成三类：
直接的严格归属、终态 408、`Idled` 落在 HEAD 的序号上。

第三类由 `theories/HSCases.v` **判定掉**：那个序号上的方法就是 HEAD，
所以响应头部决定整个条款（`HSInduct.idle_head_decides`），
而它需要的前提就是 `HSFiled.run_file_strict` 在**那一个序号**上的前提
（`HSInduct.keep400_idle_head_strict`）。

于是三类的现状是：

| 类 | 现状 |
| --- | --- |
| 分帧条件成立 | **直接给出严格归属** |
| 终态 408 | 头部只对 HEAD 判定（`HSCases.case_408`），其他方法的正文那一半开着 |
| `Idled` 落在 HEAD 序号 | **头部判定**，条款由 `keep400_idle_head_strict` 给出 |

## 3. 还剩下的唯一义务

`HSInduct.refusal_body_is_the_gap`：在一个拒绝上（状态码 ≥ 300 且非 304），
方法不是 HEAD 时头部**判定不了**，而这次交换也不是隧道。

所以本轮**没有任何结果**兑现的那一条义务是：
**一个答复带正文方法的拒绝，其 `HFDuplex.SentAs` 的正文那一半。**

`HSFixed.DomShould` 与 `HSFixed.DomKeep` 就卡在这一条上，
以及另一个问题：**这条义务真正咬人的那些状态，在那两个域里究竟可不可达。**

## 4. 这一批没有做什么

- 没有证明每一条 `DomShould` 或 `DomKeep` 的运行都是某个 `ButRun`。
  `ButRun` 的步条件是假设，不是从域推出来的。
- 没有闭合带正文方法的拒绝那一类。
- 没有把「已知反例都被排除」当作安全性证明——那在 HS-IV-R 第六批里已经写明。

## 5. 检查

- `scripts/check-hs.sh`：53 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
