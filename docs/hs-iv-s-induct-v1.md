<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1279 -->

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

## 2. `DomKeep400` 上第三类里 HEAD 那一半（HS402、HS-F182）

`HSTimeout.keep400_cases` 把 `HSAlign.DomKeep400` 覆盖成三类：
直接的严格归属、终态 408、`Idled` 落在 HEAD 的序号上。

第三类上，`theories/HSCases.v` 解决的是 **HEAD 对应的那一半正文义务**：
那个序号上的方法就是 HEAD，所以响应头部决定整个条款
（`HSInduct.idle_head_decides`），而它需要的前提就是
`HSFiled.run_file_strict` 在**那一个序号**上的前提
（`HSInduct.keep400_idle_head_strict`）。

**按 HS-F182，这不是该类的完整运行层判定**，原来写「判定掉」范围过宽。
`keep400_idle_head_strict` 仍然要求：该序号上组只含一条响应、
客户端在那里还没归档、这一组的某一份写出字节已被客户端输入覆盖、
前缀条款 `HSTail.GotInvBut`，以及归档那一步的序号关系。
所以 `keep400_cases` 的三类覆盖**照旧保留，一个待证分支都没有删**。

于是三类的现状是：

| 类 | 现状 |
| --- | --- |
| 分帧条件成立 | **直接给出严格归属** |
| 终态 408 | 头部只对 HEAD 判定（`HSCases.case_408`），其他方法的正文那一半开着 |
| `Idled` 落在 HEAD 序号 | 只解决了 **HEAD 那一半正文义务**（`keep400_idle_head_strict`），该类仍为待证分支 |

## 2a. 最终响应归档走的是哪个构造子（HS-F178）

`HFClientConn.K_final` 把被答复的请求移出等待队列而不动发送记录，
所以可达状态上拥有者序号**加一**（`HSFiled.owner_advance`）；
序号不变的那一步对应的是中间响应。400 与 408 都是最终响应。

所以 400 与 408 走的是 `BR_advance` 而不是 `BR_file`。
`HSInduct.butrun_final_step` 把这一步接上：由 `HSFiled.filed_once` 与
`HSStart.run_start_gotat_advance` 给出该序号上的 `HSTail.GotAt`，
于是这一步确为一个 `ButRun`。

这是**一个构造子在一个序号上的义务**，不是归纳的覆盖性：
它说的是要供给什么，不是哪个域供给了它。

## 3. 还剩下的两项义务

本轮**没有任何结果**兑现的义务有两项，两项都未完成。

**义务一：一个答复带正文方法的拒绝，其 `HFDuplex.SentAs` 的正文那一半。**
`HSInduct.refusal_body_is_the_gap` 把它点名出来：在一个拒绝上（状态码 ≥ 300
且非 304），方法不是 HEAD 时头部**判定不了**，而这次交换也不是隧道。附带的
问题是：这条义务真正咬人的那些状态，在那两个域里究竟可不可达。

**义务二：冻结执行域的运行是不是都是 `ButRun`。**
`ButRun` 的每一步条件都是本文**假设**下来的，不是从 `HSFixed.DomKeep` 或
`HSFixed.DomShould` 推出来的。所以 `butrun_strict` 是一条条件定理，域里任意
一条运行能不能套用它，本文没有回答。

两项都开着，所以本文不主张「只剩一项义务」。`HSFixed.DomShould` 与
`HSFixed.DomKeep` 的判定同时卡在这两项上。

## 4. 这一批没有做什么

- 没有证明每一条 `DomShould` 或 `DomKeep` 的运行都是某个 `ButRun`（第 3 节义务二）。
  `ButRun` 的步条件是假设，不是从域推出来的。
- 没有闭合带正文方法的拒绝那一类（第 3 节义务一）。
- 没有把「已知反例都被排除」当作安全性证明——那在 HS-IV-R 第六批里已经写明。

## 5. 检查

- `scripts/check-hs.sh`：53 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
