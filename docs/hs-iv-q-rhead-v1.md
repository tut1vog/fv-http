# HTTP 标准安全性 HS-IV-Q（第一批）：响应头的唯一性与跨端关闭保持

<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1084 -->

本文是 HS-IV-Q 的第一批，机证全部在 `theories/HSRHead.v`（27 条陈述，无公理）。
覆盖 HS346–HS355，即评审定的最高优先级那一段；HS356–HS365 不在本文内。

本轮一条新的执行域也没有增加。这一点是刻意的：上一轮的判定表已经说明，
继续往执行域里加安全前提只会把要证的东西写进假设，
真正缺的是「在没有全局分帧一致性的前提下，把客户端归档的那条响应和服务器写出的那条响应认成同一条消息」。
本文做的就是这件事的头部那一半。

## 1. 为什么头部这一层可以绕开分帧

`Response.resp_unique` 只对同一个请求方法成立，原因不在头部，而在正文：
一条响应的正文边界要看方法（`HEAD`、204、304 都没有正文），所以两个方法下对同一串字节的解析会得出不同的整条响应。

但 `Response.RHead` 的定义里根本没有方法这个参数（构造子 `RH_intro` 只要求状态行与字段段），
于是同一串字节上的两次头部解析必然是同一次解析。机证走的是 `theories/Response.v` 自己的套路：

1. `Response.RHead_mono` 加上 `Response.rprofile_le_lenient`，把任意两个 profile 的解析都搬到 `rlenient` 上；
2. `Response.rhead_exec_complete` 把解析变成一次函数求值——`rhead_exec` 只吃输入，不吃方法；
3. 两次求值的结果相等，`injection` 给出版本、状态码、原因短语和剩余输入都相同，字段段则各自与同一个 `fs'` 相似；
4. `SpRun.fs_sim` 的对称性与传递性把它变成两者互相相似。

这就是 **HS346**（`HSRHead.rhead_one`）。它的代价只有一次 `lia`：取 `n := S (length x)`。

**HS347** 是它在字段层面的两个推论：`SpRun.field_values_sim` 给出每个字段名下的取值在语义上一致
（`HSRHead.rhead_field_values`），`HFDuplex.says_close_sim` 给出 close 声明相同（`HSRHead.rhead_says_close`）。
整条响应那一层是 `HSRHead.resp_head_one`：两次 `Response.Resp`（方法不同、profile 不同、是否已到末尾不同）
在同一串字节上给出相同的版本、状态码、原因短语，字段相似，close 声明相同。
正文留在外面，这正是方法真正起作用的地方。

**HS348 与 HS349** 是前缀保持。`HSRHead.rhead_more` 说头部解析不受后来字节影响
（`HSRHead.pline_more`、`HSRHead.fields_more`：对 `Fields` 的五个构造子逐一搬运），
`HSRHead.rhead_prefix_one` 随即给出：前缀上读出的头部，就是任何扩展上读出的头部。
客户端总是在「还会再来字节」的状态下读响应头，所以这一条是后面几节能用上 HS346 的前提。

## 2. 跨端关闭保持（HS350）

HS-F147 指出 HS315 到 HS316 之间缺一步：服务器声明关闭的那条响应，
与客户端实际归档的那条响应之间，close 字段是否保持。
当时能想到的只有借归属定理，而归属定理以 `HFMulti.Framings` 为前提，于是循环。

本轮用头部唯一性绕开了它。`HSRHead.written_close_kept`：
服务器把响应 `r` 按 `RSer.rser` 写出（`RSer.rser_ok` 为真，这正是 `RSer.rser_roundtrip` 的前提），
客户端在以 `rser r` 开头的字节上读出 `r2`，那么

- `rsp_status r2 = rsp_status r`，
- `rsp_fields r2` 与 `rsp_fields r` 相似，
- `says_close (rsp_fields r2) = says_close (rsp_fields r)`。

**客户端按哪个方法读、读到了多少、profile 严格还是宽松，都不进入前提**，也没有用到任何归属定理，
所以这一步不循环。`HSRHead.written_close_stops` 把它接到 `HSClose.close_stops_client` 上：
这样的客户端此后不再归档任何响应。

## 3. `CloseKept` 改成只针对最终响应（HS351、HS352）

HS-F152 指出 `HSClose.CloseKept` 的写法强于链条所需：
它把一组最后一条响应的 close 声明要求传到该序号下的**每一条**记录，中间响应也在内。
链条用到的只有一条——一条带 close 的记录就足以让客户端停下。

`HSRHead.CloseKeptFinal` 是切下来的版本，多了一个前提 `Response.interim (rsp_status r) = false`。
`HSRHead.close_kept_final` 给出 `CloseKept ⟹ CloseKeptFinal`，
`HSRHead.close_final_stops` 与 `close_final_stops_filing` 说明切完之后 HS316 那一步照样走得通。
也就是说，中间响应上的那部分义务从来没有被用过，可以直接撤掉。

HS352 把两件事合起来：`HSRHead.ReadAligned` 把「客户端在该序号上的记录是从那一组最后一条响应的字节上读出的」
单独写成一个条件，`HSRHead.aligned_close_kept`、`aligned_close_final` 说明在它之下关闭保持成立。
**于是剩下的不再是一个关于 close 的问题，而是一个关于字节位置的问题。**

## 4. 服务器一侧的对齐义务已经消解（HS353–HS355）

上一节那个条件里有两半：服务器那边确实写出了那串字节，客户端那边确实在那串字节上读。
前一半本轮证完了。

服务器把一条响应放上线路只有两种方式（`HFDuplex.Wrote` 的三个构造子）：
`W_final` 与 `W_interim` 用 `HFOctets.RspOctets`（整条响应的字节），
`W_close` 用 `HFOctets.ByClose`（头部之后靠关闭定界的正文）。
两者给出同一件事——**那串字节以该响应的头部开头**，这就是 `HSRHead.HeadOctets`
（`HSRHead.rspoctets_head` 取 `HFOctets.Spells` 在 `z := []` 上的实例，`HSRHead.byclose_head` 直接读定义）。
`HSRHead.head_octets_close` 是它与第 1 节的合流：在这样的字节上读出的任何响应，
版本、状态码与 close 声明都与服务器写出的那条一致，字段相似。

**HS354** 把一组内部的位置理清：`HSRHead.wrote_last` 对 `HFDuplex.Wrote` 归纳，
给出一组的字节以该组**最后一条**响应的头部字节结尾（`HSRHead.wrote_nonnil`、`last_cons_ne` 是其中的小件），
`HSRHead.replies_split` 对 `HFServerConn.Replies` 归纳，给出一组的字节在服务器已写出的文本里占一段，
`HSRHead.replied_wrote` 把 `HFServerConn.Replied` 的三支（`Took`、`Refused`、`Idled`）统一成一个 `Wrote`。

**HS355** 是服务器那一半的结论：`HSRHead.server_last_head`——
对任何服务器运行已经写出的任何一组，`s_out s ++ s_left s` 里确实有一段字节，
以该组最后一条响应的头部开头。**这里没有假设任何分帧一致性**，它出自写出那一步本身。

于是剩下的条件只剩客户端那一半：`HSRHead.GotAtGroup`——
客户端在序号 `i` 上归档的记录，是在该组最后一条响应的字节上读出的。
在它之下，`HSRHead.got_at_group_kept` 给出完整的 `HSClose.CloseKept`（不只是最终响应那部分），
`HSRHead.got_at_group_stops` 给出 408 链条的结论，
`HSRHead.got_at_group_head` 还额外给出状态码与字段的一致——这正是 408 论证需要的那一点归属，
**而且全程没有用到 `HFMulti.Framings`，也没有用到任何归属定理**。

## 5. 判定表的变化

| 命题 | 上一轮 | 本轮 |
| --- | --- | --- |
| 同一串字节上两次响应头解析一致（跨方法、跨 profile） | 未证（列为 HS346–HS349） | **YES**（`HSRHead.rhead_one`、`resp_head_one`） |
| 头部不受后来字节影响 | 未证 | **YES**（`HSRHead.rhead_more`、`rhead_prefix_one`） |
| 服务器写出的 close ＝ 客户端读出的 close（字节对齐时） | 只能借归属定理，循环 | **YES，非循环**（`HSRHead.written_close_kept`、`head_octets_close`） |
| `HSClose.CloseKept` 的中间响应部分 | 写在条件里 | 可撤（`HSRHead.close_kept_final`） |
| 服务器输出里存在该组最后一条响应的头部字节 | 未证 | **YES**（`HSRHead.server_last_head`） |
| 跨端关闭保持本身（`DomKeep`／`DomShould`） | OPEN | 仍 **OPEN**，但缺口收缩为 `HSRHead.GotAtGroup` 一条字节位置条件 |
| 严格响应归属在 `DomKeep`／`DomShould` 上 | OPEN | 仍 **OPEN**（HS356–HS365） |

## 6. 这些结论说了什么、没说什么

- 头部唯一性**不覆盖正文**。方法在正文边界上起的作用一点没有被削弱，
  `Response.resp_unique` 仍然只对同一方法成立，本文也没有试图推广它。
- `HSRHead.GotAtGroup` 是一个**条件，不是定理**。本文证的是在它之下关闭保持与头部归属成立，
  以及服务器那一半（`server_last_head`）无条件成立。
  客户端那一半——归档时 `c_in k` 的起点正好落在该组最后一条响应的头部——**本文没有证**。
  它需要客户端已读位置与服务器已写位置之间的对应，而这正是 HS353 任务里「避免预设完整 `Framings`」的那一句所指；
  本文把它从一个关于 close 的缺口变成一个关于偏移量的缺口，没有把它填上。
- 因此 `HSFixed.close408_stops_filing` 的未证前提**仍然未证**，
  `HSFixed.close_not_kept` 给出的反例也仍然有效：那条运行的客户端是漂移的，
  它恰恰不满足 `GotAtGroup`，两者并不矛盾。
- `HSRHead.aligned_close_final` 与 `got_at_group_kept` 是两个不同强度的条件（前者按 `RSer.rser` 写、后者按 `HeadOctets`）下的同一结论；
  后者更弱，因为 `HFOctets.ByClose` 那一支没有 `RSer.rser_ok`。
  本文没有判定两者是否等价。
- 本轮没有研究最弱条件、统一不变量或独立条件的最少数量，也没有为缺失的协议语义另建替代定义，
  更没有改动 HF 的任何定义。

## 7. 检查

- `dune build`：全库通过。
- `scripts/check-hs.sh`：37 个文件、1634 条直接导入无禁用前缀，闭包内 301 个非 HS 模块都在 `origin/main`，冻结文件未变，本文的 `hs-count` 为 1084。
- `scripts/check-readme-theorems.py` 与 `scripts/entry-docs.py`（`generate`／`reset`／`check-pr`）见 PR 描述。
