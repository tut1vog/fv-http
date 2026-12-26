<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1284 -->

# HTTP 标准安全性 HS-IV-S（第六批）：正文那一半，以及它其实不需要方法分类

机证在 `theories/HSBody.v`（HS403–HS405，11 条）。没有新增执行域。

HS402 列了两项未完成义务。这一批**兑现了第一项**，
而且兑现它用不上 HS393–HS400 为它准备的那些零件。

## 1. 这一批改正了上一批的一个判断

HS393–HS400 是从**头部**走到归属条款的：`HSRHead.wrote_single_head`
给出响应的头部字节，同一位置读出的头部与它一致，接下来条款就要求
**正文能由头部单独定死**——这正是 `HSCases.HeadDecides` 问的事，
也正是「答复带正文方法的拒绝」给不出的事。HS402 把它记为剩余义务。

这条缺口是**路线造成的**，不是条款造成的。
`HFDuplex.front_read` 本来就说：客户端在服务器写出的**整条**响应的开头处读，
读到的就是那条响应，连正文一起；而服务器一侧的 `HFDuplex.Wrote`
携带的本来就是整条响应的字节，不只是头部。那条引理要的只有一件事：
服务器为这一组写出的字节，与客户端已经读进来的字节，**从同一个位置开始**。
HS392（`HSStart.read_starts_at_group`）证的恰好就是这件事。

所以本文把这件事单独命名，证明它就是归属条款需要的全部，
并且**不带任何方法条件**地给出条款——于是也不带任何状态码条件。

## 2. 对齐前提（HS403）

```
StartsAt k s q ws w dd kk :=
  nth_error (vgroups s) (c_owner k) = Some ws /\ ws <> [] /\
  Wrote (req_method q) (offers_upgrade q) ws w dd kk /\
  ((exists z, c_in k = w ++ z) \/ (exists z, w = c_in k ++ z))
```

这是 HS392 的结论，什么都没有藏在存在量词里。
它不提分帧、不提等级、不提执行域、不提方法。

- `minvc_starts_at`：`HSIdle.MInvC` 给出它（就是 HS392）。
- `wrote_front`：一组的第一条响应与它的字节——要么是 `w` 开头处的一条完整响应，
  要么这一组就是那条随连接结束的响应。
- `starts_at_sentas`：对齐之后，客户端读到的就是这一组的第一条响应，
  **整条**，按 `HFDuplex.SentAs`，含正文。唯一漏掉的情形是：
  这一组的字节随连接结束写出，而客户端手里还有越过那个结束点的字节
  （`HSIdle.AheadC` 用写侧的附带条件排除它，`StartsAt` 不带这种条件）。
- `starts_at_sentas_open`：这一组不是随连接结束写出的（`dd = false`），则无漏。
- `starts_at_sentas_prefix`：客户端只读进了服务器写出字节的一个前缀时，
  连接结束与否都无所谓。
- `starts_at_body`：正文那一半单独摘出来说一遍。

## 3. 第一项义务已兑现（HS404）

`refusal_body_closed`：在一个拒绝上（状态码 ≥ 300 且非 304、方法不是 HEAD），
头部**确实**定不下正文（`HSInduct.refusal_body_is_the_gap` 原样引用），
而归属条款**照样成立**。

`starts_at_gotat`：分离归纳那一步要的 `HSTail.GotAt`，由对齐前提单独给出。
`HSStart.run_start_gotat` 要求「一组只有一条响应」和「方法不带正文」，两条都不需要。

`minvc_gotat`：同一件事在运行层，取代 `HSStart.run_start_gotat`。
方法条件换成的不是对响应的条件，而是对这一组写出方式的条件
——它不随连接结束——那也正是 `starts_at_sentas` 唯一漏掉的情形。

## 4. 两项义务现在的状态（HS405）

| 义务 | 状态 |
| --- | --- |
| 一：答复带正文方法的拒绝，其 `SentAs` 的正文那一半 | **已兑现**（`body_obligation_discharged`），代价是一条对齐前提 |
| 二：冻结执行域的运行是不是都是 `HSInduct.ButRun` | **仍未完成** |

第一项现在**换了形状而不是消失**：条款本身对任意方法、任意状态码都成立，
剩下的是**对齐前提自己**（`StartsAt`），而那是读点的性质，不是响应的性质。

第二项一点没动。`alignment_is_what_is_left` 把链条摆出来：
`StartsAt` → `GotAt` → `ButRun` → `StrictAttrib` 每一环都已机证，
而**第一环没有任何域供给它**。本文只从 `HSIdle.MInvC` 证出 `StartsAt`
（`minvc_starts_at`），而 `MInvC` 自己在域上**没有判定**：HS-IV-R 证的是它在一般
`HFConn.JRun` 上过强，那条见证的服务器配置落在冻结域之外（HS-F172），
所以它在 `HSFixed.DomKeep` 与 `HSFixed.DomShould` 上成不成立，两个方向都还开着。
本批**没有**给出任何域内见证。

所以 `HSFixed.DomKeep` 与 `HSFixed.DomShould` **仍然 OPEN**，
卡的位置从「正文那一半」移到了「对齐前提」。这是个更小的缺口，不是零。

## 5. 这一批没有做什么

- 没有证明任何域供给 `StartsAt`。`MInvC` 蕴涵它，反过来没有证，
  `StartsAt` 是否严格更弱也没有证——本文只说明它的**陈述**里不含
  `HSIdle.AheadC` 的链条条件与 `Ch` 参数。
- 没有排除「随连接结束写出的一组，客户端手里还有越过结束点的字节」这一情形，
  只把它隔离成 `dd = true` 的那一支。
- 没有碰第二项义务。
- 没有撤回 HS398–HS400：`HSCases` 的三分仍然是关于头部判定的正确结果，
  只是归属条款不再需要它。

## 6. 检查

- `scripts/check-hs.sh`：54 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
