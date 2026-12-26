<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1292 -->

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

## 2. 前提的两半，分开摆（HS403、HS-F179）

上一版把**两件不同的事**叫成一个名字 `StartsAt`，报告还写它「不提分帧、不提方法」。
**那是错的。** 这里有三条性质，不能混在一起：

| 性质 | 含义 | 本文的处理 |
| --- | --- | --- |
| 字节起点一致 | 客户端读点与服务器为这一组写出的字节从同一处开始 | `HSBody.AlignedAt` |
| 按服务器自己的分帧依据写出 | 服务器用它自己的规则产生这一组 | 本文从不单独陈述 |
| 按客户端请求方法合法写出 | 同一组满足 `req_method q` 的 `HFDuplex.Wrote` | `HSBody.WroteFor` |

```
AlignedAt k w := (exists z, c_in k = w ++ z) \/ (exists z, w = c_in k ++ z)

WroteFor k s q ws w dd kk :=
  nth_error (vgroups s) (c_owner k) = Some ws /\ ws <> [] /\
  Wrote (req_method q) (offers_upgrade q) ws w dd kk

StartsAt k s q ws w dd kk := WroteFor k s q ws w dd kk /\ AlignedAt k w
```

`HSBody.starts_at_split` 把这条拆分写成等式，
`HSBody.wrote_for_is_method_relative` 单独点出带 `req_method q` 的那一半。
**`WroteFor` 是一条方法相关的分帧条件**——正是 HS-F168 指出的、
`HSIdle.MInvC` 内部可能过强的那一部分。
`HFDuplex.front_read` 本身对写出与读取用的也是同一个方法参数，
所以这里没有任何东西摆脱得了它。

所以本文的正确结论是：**在响应组相对于客户端请求方法具有合法写出解释、
并且输入前缀对齐等条件成立时，可以统一证明不同方法和状态码下的 `SentAs`。**
**尚未证明**服务器与客户端使用不同分帧依据时，单凭字节起点一致就能得到正文归属。

- `minvc_starts_at`：`HSIdle.MInvC` 给出它（就是 HS392）。
- `wrote_front`：一组的第一条响应与它的字节——要么是 `w` 开头处的一条完整响应，
  要么这一组就是那条随连接结束的响应。
- `starts_at_sentas`：对齐之后，客户端读到的就是这一组的第一条响应，
  按 `HFDuplex.SentAs`：**头部语义一致，客户端正文是服务器决定正文的前缀**
  （HS-F180：是前缀关系，不是相等）。唯一漏掉的情形是：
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
| 一：答复带正文方法的拒绝，其 `SentAs` 的正文那一半 | **在这一形式下已兑现**（`body_obligation_discharged`）：代价是方法相关的 `WroteFor` 加上字节对齐 `AlignedAt` 两条前提，结论里的正文是前缀关系 |
| 二：冻结执行域的运行是不是都是 `HSInduct.ButRun` | **仍未完成** |

第一项现在**换了形状而不是消失**：条款本身对任意方法、任意状态码都成立，
剩下的是**前提自己**，而按 HS-F179 那是**两件事**——
字节位置（`AlignedAt`）与方法相关的写出关系（`WroteFor`）。
不允许把后者改个名字算进「起点对齐已解决」。

第二项一点没动，而且上一版说它的方式要**撤回**（HS-F181）。
`starts_at_gotat` 给出的是**一个构造子在一个序号上的义务**，
它**不**给出 `GotAt → ButRun`——那一步并不单独成立，
还需要路径、服务器步的 `HSKeepBut.GroupsKeep`、每一个归档步骤以及豁免序号的处理。
所以「`StartsAt` → `GotAt` → `ButRun` → `StrictAttrib` 每一环都已机证」这句撤回：
机证的是每一环**要供给什么**的陈述。
而**没有任何域供给其中任何一环**。本文只从 `HSIdle.MInvC` 证出 `StartsAt`
（`minvc_starts_at`），而 `MInvC` 自己在域上**没有判定**：HS-IV-R 证的是它在一般
`HFConn.JRun` 上过强，那条见证的服务器配置落在冻结域之外（HS-F172），
所以它在 `HSFixed.DomKeep` 与 `HSFixed.DomShould` 上成不成立，两个方向都还开着。
本批**没有**给出任何域内见证。

所以 `HSFixed.DomKeep` 与 `HSFixed.DomShould` **仍然 OPEN**，
卡的位置从「正文那一半」移到了「对齐前提」。这是个更小的缺口，不是零。

## 5. 这一批没有做什么

- 没有证明任何域供给 `StartsAt` 的任一半。`MInvC` 蕴涵它，反过来没有证，
  `StartsAt` 是否严格更弱也没有证——本文只说明它的**陈述**里不含
  `HSIdle.AheadC` 的链条条件与 `Ch` 参数。方法相关的 `WroteFor`
  仍然是 `MInvC` 里 HS-F168 点过的那一部分，**没有被消掉**。
- 没有排除「随连接结束写出的一组，客户端手里还有越过结束点的字节」这一情形，
  只把它隔离成 `dd = true` 的那一支。
- 没有碰第二项义务。
- 没有撤回 HS398–HS400：`HSCases` 的三分仍然是关于头部判定的正确结果，
  只是归属条款不再需要它。

## 6. 检查

- `scripts/check-hs.sh`：54 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
