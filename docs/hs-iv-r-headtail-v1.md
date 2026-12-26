<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1207 -->

# HTTP 标准安全性 HS-IV-R（第五批）：末尾那一条靠头部就够

机证在 `theories/HSHeadTail.v`（10 条，HS378–HS380）。没有新增执行域。

前几批留下的缺口是：末尾那个序号上需要一个**足够弱、能在分帧不一致时成立**，
又**足够强、能给出 `HFMulti.GI` 本来那一条**的条款。这一批给出一个，适用于
**自身不带正文的方法**——也就是分帧分歧真正发生的那一类。

## 1. 记录没有正文时，头部就是全部条款（HS378）

`HFDuplex.SentAs` 要两样东西：头部一致，以及记录的正文是响应正文的前缀。
`HSHeadTail.sentas_split` 把这两半明写出来。
于是 `HSHeadTail.sentas_of_head`：**记录的正文为空时，第二半自动成立，头部一致即是全部**。

`HSHeadTail.resp_body_nil`：客户端为一个不带正文的方法读出的响应，记录里确实没有正文
（`Response.RB_nobody` 是那时唯一可用的构造子）。

## 2. 共同起点给出的头部一致，含原因短语（HS379）

`HSRHead.head_octets_close` 丢掉了原因短语，而 `SentAs` 需要它。
`HSRHead.rhead_prefix_one` 本来就有，所以 `HSHeadTail.head_octets_reason` 直接读出四项：
版本、状态码、**原因短语**、字段语义。

合起来：

- `HSHeadTail.sentas_of_start`：从响应自己的起点读、方法不带正文 ⇒ `SentAs`；
- `HSHeadTail.gotat_single_head`：该序号的组只有一条响应、客户端只归档一条、
  且从那条响应的起点读 ⇒ `HSTail.GotAt`——**没有任何分帧条件**；
- `HSHeadTail.gotinv_tail_head`：接上 `theories/HSTail.v` 的分离，
  正常前缀加上这样一个序号就是完整的 `HFMulti.GotInv`。

## 3. HEAD 正是这样的方法

`HSHeadTail.head_no_body`：`Response.no_body s_HEAD st = true` 恒成立。

`HSHeadTail.head_not_tunnel`：`Response.tunnel` 不是只看方法——**101 无论问的是什么都是隧道**
（`tunnel` 的第二个析取支），这正是 HS-F159 已经要分开处理的那一支。
所以 `HSHeadTail.gotat_head_index` 带着这一个排除条件（`rsp_status r2 <> 101`），再没有别的。

结论：**HEAD 那个序号上的条款不依赖服务器如何给自己的答案定界**，
而这正是 HS-IV-Q 的超时项所在的那一类。

## 4. 这一批依赖什么、不依赖什么

- **不依赖**：`HFMulti.Framings`、客户端级别、完整 `HSIdle.MInvC`。
- **依赖**：客户端是**从那条响应自己的起点**开始读的。这一条本文**没有**提供。
  它正是 `HSStrong.strict_without_minvc` 那一族再走一步时失败的东西：
  客户端把 414 的正文当成了下一条响应的起点。
- **限制（HS380）**：对确实带正文的方法，头部一致留下 `SentAs` 的正文那一半未决，
  本文不解决（`sentas_split` 把它明写为剩下的那一半）。

## 5. 判定表

| 问题 | 状态 |
| --- | --- |
| 记录无正文时头部一致是否足以给出 `SentAs` | **是**（`sentas_of_head`） |
| 不带正文的方法读出的记录是否无正文 | **是**（`resp_body_nil`） |
| 共同起点是否给出含原因短语的头部一致 | **是**（`head_octets_reason`） |
| HEAD 序号上的条款是否依赖分帧 | **否**（`gotat_head_index`，除 101 外） |
| 客户端是否从响应自己的起点开始读 | **未证**，本批作为前提 |
| 带正文的方法的末尾条款 | **未解决**（HS380） |

## 6. 检查

- `scripts/check-hs.sh`：47 个文件通过，本文的 `hs-count` 为 1207，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
