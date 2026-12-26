<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1189 -->

# HTTP 标准安全性 HS-IV-R（第三批）：现有不变量确实过强

机证在 `theories/HSStrong.v`（7 条）。本批同时修正 HS-F170、HS-F171。没有新增执行域。

评审要求直接回答的问题是：

> 是否存在满足 `HSParse.StrictAttrib` 的可达运行，却无法满足完整的 `HSIdle.MInvC`？

**答案是存在。**（第一批的见证是 `Framings` 失败而 `MInvC` 成立，那是另一个方向，没有回答这个问题。）

## 1. 见证就在库里：HEAD 失步那条运行的中间状态

`HSIdle.head_desync_run` 的倒数第二个状态 `(dk5, ds4)`：

- 客户端已经把 414 的**头部**当作自己 HEAD 请求的整条答案读走并归档（`(0, r414head)`）；
- 还没有把 414 的**正文**当作流水线里那条 GET 的答案读走；
- 服务器那一侧已经决定并写出了 `[r414body]` 这一组。

`HSStrong.head_desync_mid` 把到这个状态的运行单独提出来
（原文把它放在 `head_desync_run` 内部的 `assert` 里）。

- `HSStrong.desync_gotinv`：`HFMulti.GotInv dk5 ds4` 成立——客户端手上那条记录
  正是服务器在该序号上决定的那条（`SentAs r414body r414head`，头部一致、正文是它的前缀）。
- `HSStrong.desync_strict`：于是 `HSParse.StrictAttrib dk5 ds4` 成立（经 `HSIdle.gotinv_strict`）。
- `HSStrong.desync_not_minvc`：而 `HSIdle.MInvC dk5 ds4` **不成立**。

## 2. 不变量为什么在这里失败

第四项要求：已消费字节相同，而且前方文本要么落在 `HSIdle.AheadC`，要么是交叉态。

- 客户端此刻正好在服务器的前沿上（`c_owner dk5 = vdone ds4 = 1`），
  所以 `AheadC` 只剩前沿那一支，它要求前方文本就是前沿自己的文本——这里是空的；
  而实际前方文本是 414 的正文 `smug_t`，非空。组内那一支要求 `c_owner < vdone`，不成立。
- 交叉那一支被 `HSIdle.crossing_no_read` 关掉：客户端在该序号上有一条已发出的请求。

于是四项中的最后一项失败，而第一项成立。

## 3. 由此定下来的两件事

- **现有不变量严格强于要证的性质**（在可达运行上）。
  `HSNeed.GotInvKept` 的前提——「运行上 `GotInv` 蕴涵 `MInvC`」——由
  `HSStrong.gotinv_not_minvc` **否定**。
- 所以携带完整 `MInvC` 的归纳**不可能**判定每一条满足性质的运行。
  要判定这些运行，只能走 `theories/HSTail.v` 的分离路线：正常前缀用原条款，
  末尾那一条用更弱的头部与终止条件。

## 4. 这一条没有说什么

- **没有说这条运行是安全的。** 再走一步，同一个客户端就把被挤占的响应归档成
  那条 GET 的答案，`GotInv` 随即失败（`HSIdle.should_head_desync` 就是这一族）。
  本批只比较两个谓词在同一个状态上的真假，不对这条运行的归宿下判断。
- 没有说 `MInvC` 的哪一项该去掉。失败的是第四项，但第四项正是客户端那一步用来定位读点的东西；
  去掉它要先有替代条款，那是 HS375 以后的工作。

## 5. HS-F170、HS-F171 的修正

- **F170**：`docs/hs-iv-q-timeout-v1.md` 与 `theories/HSTimeout.v` 开头统一为
  **三类尚未解决的情形**（请求级 408、`Idled` 与 HEAD 序号重合、读侧结束后的 400），
  并注明若把已证归属成立的普通情形算上则共四类；
  `HSAlign.Seen400Step` 的作用改写为**排除**第三类，不是「容纳」。
- **F171**：`keep400_cases` 一律写作「三分**覆盖**」，三支**未证互斥**
  （`Terminal408` 与 `StrictAttrib` 可以同时成立），不再写成「二值判定」。

## 6. 判定表

| 问题 | 状态 |
| --- | --- |
| 是否存在满足 `StrictAttrib` 却不满足完整 `MInvC` 的可达运行 | **是**（`strict_without_minvc`） |
| 运行上 `GotInv` 是否蕴涵 `MInvC` | **否**（`gotinv_not_minvc`） |
| 现有不变量是否强于要证的性质 | **是**，在可达运行上 |
| 那条见证运行本身是否安全 | **否**（再走一步 `GotInv` 失败）；本批不以此为结论 |
| 分离后的归纳能否判定这些运行 | **未判定**（HS375 以后） |

## 7. 检查

- `scripts/check-hs.sh`：45 个文件通过，本文的 `hs-count` 为 1189，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。

## 5. 这一条的适用域（HS-F172）

本批的见证用的是 `HSIdle.srv_lim`，而 `HSLimit.head_desync_excluded` 已证该配置
不满足 `HFLimits.LimitsOk`，所以它在三个冻结域之外。于是：

| 命题 | 状态 |
| --- | --- |
| 一般 `HFConn.JRun` 上完整 `MInvC` 是否过强 | **YES**（本批） |
| `HSFixed.DomKeep` 上是否过强 | **OPEN** |
| `HSFixed.DomShould` 上是否过强 | **OPEN** |

不能由域外见证断言冻结域必须放弃完整 `MInvC`。
